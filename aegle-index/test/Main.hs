module Main (main) where

import Aegle.Prelude
import Aegle.Core.Name qualified as TS
import Aegle.Core.Term qualified as Core
import Aegle.Database.Backend qualified as DB
import Aegle.Index qualified as Index
import Aegle.Index.Dependencies
import Aegle.Index.Metadata (Graph (..), Row (..), closureKey)
import Control.Foldl qualified as Foldl
import Data.IORef
import Data.List (isInfixOf, isSuffixOf, nub)
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Data.Set qualified as S
import Agda.Interaction.Library (parseLibName)
import Control.Exception (try)
import Paths_aegle_index (getDataFileName)
import System.Directory
import System.Environment (setEnv)
import System.FilePath
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = do
  -- Isolate the tests from the user's Agda configuration. The libraries file
  -- lets Agda resolve `depend: dependency-base`.
  agdaDir <- (</> "aegle-index-test-agda") <$> getTemporaryDirectory
  createDirectoryIfMissing True agdaDir
  base <- getDataFileName "test/fixtures/dependency-base/dependency-base.agda-lib"
  inc <- incrementalDir
  createDirectoryIfMissing True (inc </> "base")
  writeFile (inc </> "base" </> "inc-base.agda-lib") "name: inc-base\ninclude: src\n"
  writeFile (agdaDir </> "libraries") (unlines [base, inc </> "base" </> "inc-base.agda-lib"])
  setEnv "AGDA_DIR" agdaDir
  defaultMain tests

-- | Libraries written by the incremental test. Agda resolves their @depend:@
-- through the libraries file, so the location is fixed.
incrementalDir :: IO FilePath
incrementalDir = (</> "aegle-index-test-incremental") <$> getTemporaryDirectory

tests :: TestTree
tests = testGroup "Aegle.Index"
  [ testCase "reexports refer to indexed definitions" do
      fixture <- getDataFileName "test/fixtures/reexports"
      fragments <-
        Index.index (config fixture) silentLogger Index.silentReporter (Foldl.generalize (Foldl.premap DB.moduleContent Foldl.list))

      let definitions = allDefinitions fragments
          exports = exportsFrom "Reexports" fragments
          indexedNames = S.fromList $ map (.name) definitions
          exportedNames = map (.exportAs.name) exports

      -- ordinary reexports survive
      assertBool "zero should be exported" $ "zero" `elem` exportedNames
      assertBool "suc should be exported" $ "suc" `elem` exportedNames
      -- erased reexports disappear
      assertBool "erased definitions should not be exported" $
        all (`notElem` exportedNames) ["lzero", "lsuc", "_⊔_", "Setω"]
      -- remaining reexports have an indexed target
      assertBool "reexports should reference indexed definitions" $
        all (\e -> e.canonicalName `S.member` indexedNames) exports
  , testCase "progress events cover both phases of every library" do
      fixture <- getDataFileName "test/fixtures/reexports"
      events <- newIORef []
      _ <-
        Index.index (config fixture) silentLogger (\e -> modifyIORef events (e :))
          (Foldl.generalize Foldl.length)
      events <- reverse <$> readIORef events

      let steps library phase =
            [e.step | e <- events, e.library == library, e.phase == phase]
          modules library phase =
            [path | Index.ModuleFinished _ _ path _ <- steps library phase]
          isDefinition = \case Index.DefinitionTranslated {} -> True; _ -> False

      for_ [Index.Collect, Index.Translate] \phase -> do
        case steps "reexports-test" phase of
          Index.LibraryStarted 1 : _ -> pure ()
          s -> assertFailure $ "unexpected first step: " <> show (take 1 s)
        case reverse (steps "reexports-test" phase) of
          Index.LibraryFinished 1 _ : _ -> pure ()
          s -> assertFailure $ "unexpected last step: " <> show (take 1 s)
        length (modules "reexports-test" phase) @?= 1
        -- the primitive library is traversed as well
        assertBool "agda-builtins modules" $ not $ null $ modules "agda-builtins" phase

      assertBool "definition events in the translate phase" $
        any isDefinition (steps "reexports-test" Index.Translate)
      assertBool "no definition events in the collect phase" $
        not $ any isDefinition (steps "reexports-test" Index.Collect)
  , localOption (mkTimeout 120_000_000) $
      testCase "definitions exceeding the time limit are translated opaquely" do
        fixture <- getDataFileName "test/fixtures/expensive"
        events <- newIORef []
        fragments <-
          Index.index
            (Index.Config [Index.LibraryConfig (Index.AllExcept mempty) fixture] (Just 0.5) Nothing False mempty)
            silentLogger
            (\e -> modifyIORef events (e :))
            (Foldl.generalize (Foldl.premap DB.moduleContent Foldl.list))
        events <- readIORef events

        let timedOut = [name | Index.DefinitionTimedOut name <- map (.step) events]
            skipped = [name | Index.DefinitionSkipped name <- map (.step) events]
            body name = [isJust d.body | d <- allDefinitions fragments, d.name.name == name]

        assertBool "D28 should time out" $ "Expensive.D28" `elem` timedOut
        assertBool "D1 should not time out" $ "Expensive.D1" `notElem` timedOut
        skipped @?= []
        -- D28 stays searchable, as an opaque definition
        body "D28" @?= [False]
        body "D1" @?= [True]
        -- interrupted translations do not affect later ones
        body "After" @?= [True]
  , localOption (mkTimeout 60_000_000) $
      testCase "definitions with unconfirmed termination stay opaque" do
        fixture <- getDataFileName "test/fixtures/nonterminating"
        fragments <-
          Index.index (autoConfig fixture) silentLogger Index.silentReporter (Foldl.generalize (Foldl.premap DB.moduleContent Foldl.list))

        let definitions = allDefinitions fragments
            transparent name =
              [isJust d.body | d <- definitions, d.name.name == name]

        -- `iterate` is indexed, but its body is not unfolded
        transparent "iterate" @?= [False]
        -- terminating aliases remain transparent
        transparent "Pred" @?= [True]
  , testCase "unconfigured dependencies are reported before indexing" do
      user <- getDataFileName "test/fixtures/dependency-user"
      result <-
        try @MissingDependencies $
          Index.index (config user) silentLogger Index.silentReporter (Foldl.generalize Foldl.length)
      case result of
        Left (MissingDependencies missing) ->
          missing
            @?= [MissingDependency (parseLibName "dependency-user") (parseLibName "dependency-base")]
        Right n -> assertFailure $ "indexing succeeded with " <> show n <> " fragments"
  , testCase "libraries that define the same module are rejected" do
      as <- getDataFileName "test/fixtures/duplicate-a"
      bs <- getDataFileName "test/fixtures/duplicate-b"
      result <-
        try @DuplicateModules $
          Index.index
            (Index.Config [Index.LibraryConfig Index.None p | p <- [as, bs]] Nothing Nothing False mempty)
            silentLogger
            Index.silentReporter
            (Foldl.generalize Foldl.length)
      case result of
        Left (DuplicateModules dups) ->
          dups @?= [("Shared", [parseLibName "duplicate-a", parseLibName "duplicate-b"])]
        Right n -> assertFailure $ "indexing succeeded with " <> show n <> " fragments"
  , testCase "a library that waited for its dependency keeps its place" do
      dirs <- traverse (getDataFileName . ("test/fixtures/" <>)) ["dependency-base", "dependency-user", "reexports"]
      started <- newIORef []
      _ <-
        Index.index
          (Index.Config [Index.LibraryConfig Index.None p | p <- dirs] Nothing Nothing False mempty)
          silentLogger
          (\e -> case e.step of
              Index.LibraryStarted _ | e.phase == Index.Collect -> modifyIORef started (e.library :)
              _ -> pure ())
          (Foldl.generalize Foldl.length)
      order <- reverse <$> readIORef started
      filter (/= "agda-builtins") order @?= ["dependency-base", "dependency-user", "reexports-test"]
  , testCase "configured dependencies are indexed" do
      base <- getDataFileName "test/fixtures/dependency-base"
      user <- getDataFileName "test/fixtures/dependency-user"
      fragments <-
        Index.index
          (Index.Config [Index.LibraryConfig Index.None p | p <- [base, user]] Nothing Nothing False mempty)
          silentLogger
          Index.silentReporter
          (Foldl.generalize (Foldl.premap DB.moduleContent Foldl.list))
      let names = map (.name.name) (allDefinitions fragments)
      assertBool "useUnit should be indexed" $ "useUnit" `elem` names
      assertBool "Unit should be indexed" $ "Unit" `elem` names
  , localOption (mkTimeout 60_000_000) $
      testCase "large natural-number literals are not expanded" do
        fixture <- getDataFileName "test/fixtures/literals"
        fragments <-
          Index.index (config fixture) silentLogger Index.silentReporter (Foldl.generalize (Foldl.premap DB.moduleContent Foldl.list))
        let signature name =
              [show d.signature | d <- allDefinitions fragments, d.name.name == name]
        case signature "small" of
          [sig] -> assertBool "3 is unary" $ T.count "suc" (T.pack sig) >= 3
          sigs -> assertFailure $ "unexpected signatures: " <> show sigs
        case signature "large" of
          [sig] -> do
            assertBool "8380415 is a constant" $ "8380415" `isInfixOf` sig
            assertBool "the signature is small" $ length sig < 10_000
          sigs -> assertFailure $ "unexpected signatures: " <> show (map (take 200) sigs)
  , testCase "an unknown module below many import paths gives no key at once" do
      -- 2^60 paths lead from the top to the unknown module
      let name side i = T.pack (side : show (i :: Int))
          row i = Row {sourceHash = 0, imports = if i == 0 then ["unknown"] else [name 'a' (i - 1), name 'b' (i - 1)], collected = Nothing}
          rows = M.fromList [(name side i, row i) | i <- [0 .. 60], side <- "ab"]
          key known = fst $ closureKey (Graph {nodes = 1 <$ rows', rows = rows'}) mempty (name 'a' 60)
            where rows' = known <> rows
      isNothing (key mempty) @?= True
      isJust (key (M.singleton "unknown" (Row {sourceHash = 0, imports = [], collected = Nothing}))) @?= True
  , testCase "import-only files are recorded without typechecking" do
      fixture <- getDataFileName "test/fixtures/import-barrel"
      events <- newIORef []
      fragments <-
        Index.index (config fixture) silentLogger (\e -> modifyIORef events (e :))
          (Foldl.generalize Foldl.list)
      events <- reverse <$> readIORef events

      let names = map (.name.name) (allDefinitions (map DB.moduleContent fragments))
          barrel = [f | f <- fragments, f.source.moduleName == "Barrel"]
          skipped phase =
            [ path
            | e <- events
            , e.library == "import-barrel-test"
            , e.phase == phase
            , Index.ModuleSkipped _ _ path _ <- [e.step]
            ]
      assertBool "Kept.unit should be indexed" $ "unit" `elem` names
      case barrel of
        [f] -> do
          f.fingerprint @?= "format 1;agda " <> T.pack Index.agdaVersion <> ";import-only"
          case f.content of
            Just fragment ->
              assertBool "Barrel has no definitions" $ null fragment.definitions
            Nothing -> assertFailure "Barrel should be stored on the first pass"
        fs -> assertFailure $ "expected one Barrel fragment, got " <> show (length fs)
      for_ [Index.Collect, Index.Translate] \phase ->
        case skipped phase of
          [path] -> assertBool path ("src/Barrel.agda" `isSuffixOf` path)
          paths -> assertFailure $ "expected Barrel to be skipped, got " <> show paths
  , testCase "open import is still typechecked" do
      fixture <- getDataFileName "test/fixtures/open-import"
      events <- newIORef []
      _ <-
        Index.index (config fixture) silentLogger (\e -> modifyIORef events (e :)) (Foldl.generalize Foldl.length)
      problems <- (\es -> [p | Index.ModuleIncomplete _ _ _ p <- map (.step) es]) <$> readIORef events
      case problems of
        [p] -> do
          p.kind @?= Index.Failed
          assertBool (T.unpack p.detail) $ "Missing.NotThere" `T.isInfixOf` p.detail
        _ -> assertFailure $ "expected one failed module, got " <> show problems
  , testCase "incremental indexing gives the result of a full index" do
      dir <- incrementalDir
      let source lib name = dir </> lib </> "src" </> name <.> "agda"
          library lib depends = do
            createDirectoryIfMissing True (dir </> lib </> "src")
            writeFile (dir </> lib </> "inc-" <> lib <.> "agda-lib") $
              unlines (["name: inc-" <> lib, "include: src"] <> depends)
      library "base" []
      library "user" ["depend: inc-base"]
      writeFile (source "base" "Base") $
        unlines
          [ "module Base where",
            "module Inner where",
            "  Alias : Set₁",
            "  Alias = Set",
            "postulate f : Inner.Alias → Inner.Alias"
          ]
      writeFile (source "base" "Other") "module Other where\npostulate A : Set\n"
      -- re-exporting the module under the automatic policy makes Alias transparent
      writeFile (source "user" "User") "module User where\nopen import Base public\n"

      let base = Index.LibraryConfig Index.None (dir </> "base")
          user = Index.LibraryConfig (Index.AllExcept mempty) (dir </> "user")
      store <- memoryStore
      initial <- incrementally store [base] mempty
      extended <- incrementally store [base, user] initial.modules
      full <- flip (incrementally' [base, user]) mempty =<< memoryStore
      extended.modules @?= full.modules
      assertBool "Base was translated again" $ "Base" `elem` extended.translated
      assertBool "Other was not loaded" $ "Other" `notElem` (extended.translated <> extended.collected)

      unchanged <- incrementally store [base, user] extended.modules
      (unchanged.collected, unchanged.translated) @?= ([], [])
      unchanged.modules @?= full.modules

      appendFile (source "base" "Base") "postulate g : Inner.Alias\n"
      changed <- incrementally store [base, user] unchanged.modules
      full <- flip (incrementally' [base, user]) mempty =<< memoryStore
      changed.modules @?= full.modules
      sort (nub changed.collected) @?= ["Base", "User"]
  , testCase "failed, timed-out and blocked modules are recorded and retried" do
      dir <- (</> "aegle-index-test-problems") <$> getTemporaryDirectory
      removePathForcibly dir
      let source name = dir </> "problems" </> "src" </> name <.> "agda"
      createDirectoryIfMissing True (dir </> "problems" </> "src")
      writeFile (dir </> "problems" </> "problems.agda-lib") "name: problems\ninclude: src\n"
      writeFile (source "Fine") "module Fine where\npostulate A : Set\n"
      writeFile (source "Wrong") "module Wrong where\npostulate A : Set\nwrong : A\nwrong = Set\n"
      writeFile (source "Slow") $
        unlines
          [ "module Slow where",
            "open import Agda.Builtin.Nat",
            "open import Agda.Builtin.Equality",
            "ack : Nat → Nat → Nat",
            "ack zero n = suc n",
            "ack (suc m) zero = ack m 1",
            "ack (suc m) (suc n) = ack m (ack (suc m) n)",
            "slow : ack 4 2 ≡ 0",
            "slow = refl"
          ]
      -- imported below a module, after the alphabetically later dependency
      writeFile (source "Before") "module Before where\nmodule M where\n  open import Slow\n"

      problems <- newIORef mempty
      store <- memoryStoreWith problems
      let library = Index.LibraryConfig Index.None (dir </> "problems")
          index stored = do
            checked <- Index.validate (Index.Config [library] Nothing (Just 5) False mempty) silentLogger
            fragments <-
              Index.runChecked checked store (fmap fst stored) (\_ -> pure ()) (Foldl.generalize Foldl.list)
            pure $ foldl' applyFragment stored fragments
          names = sort . mapMaybe (\k -> [coerce k.moduleName | coerce k.library == ("problems" :: T.Text)] !? 0) . M.keys
          kinds = map (\(k, v) -> (coerce k.moduleName :: T.Text, v.kind)) . M.toList <$> readIORef problems

      first <- index mempty
      names first @?= ["Fine"]
      recorded <- kinds
      recorded @?= [("Before", Index.Blocked), ("Slow", Index.TimedOut), ("Wrong", Index.Failed)]

      writeFile (source "Wrong") "module Wrong where\npostulate A : Set\n"
      writeFile (source "Slow") "module Slow where\npostulate B : Set\n"
      second <- index first
      names second @?= ["Before", "Fine", "Slow", "Wrong"]
      kinds >>= (@?= [])
  , testCase "interface-only indexing never type-checks" do
      dir <- (</> "aegle-index-test-interfaces") <$> getTemporaryDirectory
      removePathForcibly dir
      createDirectoryIfMissing True (dir </> "iface" </> "src")
      writeFile (dir </> "iface" </> "iface.agda-lib") "name: iface\ninclude: src\n"
      writeFile (dir </> "iface" </> "src" </> "A.agda") "module A where\npostulate T : Set\n"
      writeFile (dir </> "iface" </> "src" </> "B.agda") "module B where\nopen import A\npostulate t : T\n"
      let index interfaceOnly = do
            problems <- newIORef mempty
            store <- memoryStoreWith problems
            checked <-
              Index.validate
                (Index.Config [Index.LibraryConfig Index.None (dir </> "iface")] Nothing Nothing interfaceOnly mempty)
                silentLogger
            fragments <- Index.runChecked checked store mempty (\_ -> pure ()) (Foldl.generalize Foldl.list)
            kinds <- map (.kind) . M.elems <$> readIORef problems
            pure (kinds, foldl' applyFragment mempty fragments)

      (missing, none) <- index True
      missing @?= [Index.NoInterface, Index.Blocked]
      assertBool "indexed without interfaces" $ all ((/= "iface") . (coerce :: TS.LibName -> T.Text) . (.library)) (M.keys none)

      (_, full) <- index False
      (problems, loaded) <- index True
      problems @?= []
      loaded @?= full
  , testCase "a shared translation is not reused in another context" do
      dir <- (</> "aegle-index-test-shared") <$> getTemporaryDirectory
      removePathForcibly dir
      createDirectoryIfMissing True (dir </> "shared" </> "src")
      writeFile (dir </> "shared" </> "shared.agda-lib") "name: shared\ninclude: src\n"
      -- Both arguments of G contain the same Agda term, F applied to the
      -- variable with index 1. The Level binder is erased, so the two
      -- occurrences translate to different indices.
      writeFile (dir </> "shared" </> "src" </> "Shared.agda") $
        unlines
          [ "module Shared where",
            "open import Agda.Primitive",
            "postulate",
            "  F : Set → Set → Set",
            "  G : Set → Set₁ → Set",
            "  K : Set → Level → Set",
            "  J : Set → Set → Set",
            "  h : (X : Set) → G ((l : Level) → K (F X X) l) ((Y : Set) → J (F X X) Y)"
          ]
      checked <-
        Index.validate
          (Index.Config [Index.LibraryConfig Index.None (dir </> "shared")] Nothing Nothing False mempty)
          silentLogger
      fragments <- Index.runChecked checked Index.noStore mempty (\_ -> pure ()) (Foldl.generalize Foldl.list)
      let global = Core.Opaque . TS.QName "shared" "Shared"
          apply f n = Core.App (Core.App (global f) (Core.Var n)) (Core.Var n)
      [ show d.signature
        | d <- concatMap (foldMap (.definitions) . (.content)) fragments,
          d.name.name == "h"
        ]
        @?= [ show . Core.Pi "X" Core.U $
                Core.App
                  (Core.App (global "G") (Core.App (global "K") (apply "F" 0)))
                  (Core.Pi "Y" Core.U (Core.App (Core.App (global "J") (apply "F" 1)) (Core.Var 0)))
            ]
  , testCase "a string literal in a type becomes a constant" do
      dir <- (</> "aegle-index-test-literal") <$> getTemporaryDirectory
      removePathForcibly dir
      createDirectoryIfMissing True (dir </> "literal" </> "src")
      writeFile (dir </> "literal" </> "literal.agda-lib") "name: literal\ninclude: src\n"
      writeFile (dir </> "literal" </> "src" </> "Literal.agda") $
        unlines
          [ "module Literal where",
            "open import Agda.Builtin.String",
            "open import Agda.Builtin.Char",
            "postulate",
            "  P : String → Char → Set",
            "  p : P \"a.b\" 'c'"
          ]
      checked <-
        Index.validate
          (Index.Config [Index.LibraryConfig Index.None (dir </> "literal")] Nothing Nothing False mempty)
          silentLogger
      fragments <- Index.runChecked checked Index.noStore mempty (\_ -> pure ()) (Foldl.generalize Foldl.list)
      let constant m x = Core.Opaque (TS.QName "agda-builtins" m x)
      [ show d.signature
        | d <- concatMap (foldMap (.definitions) . (.content)) fragments,
          d.name.libName == "literal",
          d.name.name == "p"
        ]
        @?= [ show $
                Core.App
                  (Core.App (Core.Opaque (TS.QName "literal" "Literal" "P")) (constant "Agda.Builtin.String" "\"a.b\""))
                  (constant "Agda.Builtin.Char" "'c'")
            ]
  , testCase "a module copy records the definition it copies" do
      dir <- (</> "aegle-index-test-origin") <$> getTemporaryDirectory
      removePathForcibly dir
      createDirectoryIfMissing True (dir </> "origin" </> "src")
      writeFile (dir </> "origin" </> "origin.agda-lib") "name: origin\ninclude: src\n"
      writeFile (dir </> "origin" </> "src" </> "Origin.agda") $
        unlines
          [ "module Origin where",
            "postulate A : Set",
            "module M (X : Set) where",
            "  f : X → X",
            "  f x = x",
            "  data D : Set where",
            "    c : X → D",
            "  record R : Set where",
            "    field get : X",
            "module N (Y : Set) = M Y",
            "module O = N A"
          ]
      checked <-
        Index.validate
          (Index.Config [Index.LibraryConfig Index.None (dir </> "origin")] Nothing Nothing False mempty)
          silentLogger
      fragments <- Index.runChecked checked Index.noStore mempty (\_ -> pure ()) (Foldl.generalize Foldl.list)
      let qualified q = show q.moduleName <> " " <> show q.name
          origins =
            M.fromList
              [ (qualified d.name, qualified <$> d.copyOf)
              | d <- concatMap (foldMap (.definitions) . (.content)) fragments,
                d.name.libName == "origin"
              ]
          at m x = qualified (TS.QName "origin" m x)
      M.lookup (at "Origin.M" "f") origins @?= Just Nothing
      for_
        [ (at "Origin.O" "f", at "Origin.M" "f"),
          (at "Origin.O" "D", at "Origin.M" "D"),
          (at "Origin.O.D" "c", at "Origin.M.D" "c"),
          (at "Origin.O" "R", at "Origin.M" "R"),
          (at "Origin.O.R" "get", at "Origin.M.R" "get")
        ]
        \(copy, origin) -> (copy, M.lookup copy origins) @?= (copy, Just (Just origin))
  ]
  where
    incrementally store libs = incrementally' libs store

    config fixture = Index.Config [Index.LibraryConfig Index.None fixture] Nothing Nothing False mempty
    autoConfig fixture = Index.Config [Index.LibraryConfig (Index.AllExcept mempty) fixture] Nothing Nothing False mempty

    -- index the libraries on top of the modules already stored
    incrementally' ::
      [Index.LibraryConfig] ->
      Index.Store ->
      M.Map DB.SourceModule (T.Text, String) ->
      IO Result
    incrementally' libs store stored = do
      checked <- Index.validate (Index.Config libs Nothing Nothing False mempty) silentLogger
      events <- newIORef []
      fragments <-
        Index.runChecked
          checked
          store
          (fmap fst stored)
          (\e -> modifyIORef events (e :))
          (Foldl.generalize Foldl.list)
      events <- reverse <$> readIORef events
      let started phase =
            [ T.pack (takeBaseName path)
            | e <- events
            , e.phase == phase
            , Index.ModuleStarted _ _ path <- [e.step]
            , e.library /= "agda-builtins"
            ]
      pure
        Result
          { modules = foldl' applyFragment stored fragments,
            collected = started Index.Collect,
            translated = started Index.Translate
          }

    memoryStore :: IO Index.Store
    memoryStore = newIORef mempty >>= memoryStoreWith

    memoryStoreWith :: IORef (M.Map DB.SourceModule Index.Problem) -> IO Index.Store
    memoryStoreWith problems = do
      rows <- newIORef mempty
      pure
        Index.Store
          { loadMetadata = readIORef rows,
            saveMetadata = \k v -> modifyIORef rows (M.insert k v),
            libraryStarted = \lib -> modifyIORef problems (M.filterWithKey (\k _ -> k.library /= lib)),
            saveProblem = \k v -> modifyIORef problems (M.insert k v),
            libraryFinished = \_ _ -> pure ()
          }

    applyFragment m f = case f.content of
      Just content -> M.insert f.source (f.fingerprint, show content) m
      Nothing -> m

    silentLogger :: Index.Logger
    silentLogger _ _ = pure ()

    allDefinitions :: [DB.LibraryFragment] -> [DB.Definition]
    allDefinitions = concatMap (.definitions)

    exportsFrom :: TS.ModuleName -> [DB.LibraryFragment] -> [DB.Export]
    exportsFrom name fragments =
      [ e
      | f <- fragments
      , e <- f.exports
      , e.exportAs.moduleName == name
      ]

data Result = Result
  { modules :: M.Map DB.SourceModule (T.Text, String),
    collected :: [T.Text],
    translated :: [T.Text]
  }
