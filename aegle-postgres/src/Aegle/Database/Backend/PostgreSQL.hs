{-# LANGUAGE OverloadedLists #-}
{-# LANGUAGE QuasiQuotes #-}

module Aegle.Database.Backend.PostgreSQL
  ( BuildMode (..),
    SettingsChanged (..),
    prepareBuild,
    LibrariesRemoved (..),
    beginRun,
    loadModuleMetadata,
    saveModuleMetadata,
    finishLibrary,
    clearModuleProblems,
    saveModuleProblem,
    indexStatus,
    newDbBuilder,
    newModuleBuilder,
    lockForIndexing,
    HealthCheck (..),
    DanglingExport (..),
    newDbReader,
    migrate,
    fillConstants,
    ExportedItem (..),
    exportItems,
    lookupItems,
    moduleImporters,
    statementUsers,
    namesWithParts,
    namesContaining,
    moduleExports,
    foldStatements,
    smallDefinitions,
    maxStatementBytes,
    largeStatements,
    declaredNames,
    coverage,
  )
where

import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Database.Backend hiding (loadCandidates, resolveNames)
import Aegle.Database.Feature
import Aegle.Prelude
import Control.Foldl qualified as Foldl
import Data.ByteString qualified as BS
import Data.Int
import Data.List.NonEmpty qualified as NE
import Data.Map.Lazy qualified as Lazy (fromList)
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.Encoding qualified as T
import Data.Tuple (Solo (..), getSolo)
import Data.Vector qualified as V
import Flat
import Hasql.Connection
import Hasql.Decoders qualified as Decoders
import Hasql.DynamicStatements.Snippet qualified as Snippet
import Hasql.DynamicStatements.Statement
import Hasql.Encoders qualified as Encoders
import Hasql.Executor qualified as Executor
import Hasql.Migration
import Hasql.Pipeline qualified as Pipeline
import Hasql.Session
import Hasql.Statement
import Hasql.TH
import Hasql.Transaction qualified as Tx
import Hasql.Transaction.Sessions
import Paths_aegle_postgres
import System.FilePath

--------------------------------------------------------------------------------
-- Migration

migrate :: Connection -> IO ()
migrate conn = void do
  dataDir <- getDataDir
  let migrationDir = dataDir </> "migration"
  migrationCmds <- loadMigrationsFromDirectory migrationDir
  flip run conn $ transactionNoRetry ReadCommitted Write do
    traverse runMigration (MigrationInitialization : migrationCmds)

-- | Compute the constants of the statements that were stored without them.
fillConstants :: Connection -> IO ()
fillConstants conn = do
  rows <- orThrow $ flip run conn $ statement () selectRows
  unless (V.null rows) do
    let (ids, signatures) = V.unzip rows
    found <- traverse (either (fail . T.unpack) (pure . encodeConstants) . decodeTerm) signatures
    orThrow $ flip run conn $ statement (ids, found) updateRows
    fillConstants conn
  where
    selectRows =
      [vectorStatement|
        SELECT id :: int8, original_signature :: bytea FROM library_items
        WHERE constants IS NULL ORDER BY id LIMIT 1000
      |]
    updateRows =
      [resultlessStatement|
        UPDATE library_items i SET constants = string_to_array(n.constants, ' ')
        FROM UNNEST ($1 :: int8[], $2 :: text[]) AS n (id, constants) WHERE i.id = n.id
      |]

-- | Names contain no spaces.
encodeConstants :: Term -> T.Text
encodeConstants term = T.unwords $ S.toList $ S.map (encodeQName' . ignoreLibName) $ constants term

--------------------------------------------------------------------------------
-- Types

data DbLibraryItemRow = DbLibraryItemRow
  { canonicalName :: T.Text,
    kind :: T.Text,
    signature :: BS.ByteString,
    originalSignature :: BS.ByteString,
    body :: Maybe BS.ByteString,
    arity :: Int16,
    arityHasVar :: Bool,
    polymorphic :: T.Text,
    resultHead :: T.Text,
    resultHeadTop :: Maybe T.Text,
    moduleName :: T.Text,
    position :: Int32,
    constantNames :: T.Text,
    copyOf :: Maybe T.Text
  }

data DbExportRow = DbExportRow
  { canonicalName :: T.Text,
    exportAsQual :: T.Text, -- includes lib name
    exportAsQual' :: T.Text, -- does not include lib name
    exportAsUnqual :: T.Text
  }

--------------------------------------------------------------------------------
-- Encode/decode

encodeQName :: QName -> T.Text
encodeQName (QName l m x) = coerce l <> ";" <> coerce m <> "." <> coerce x

decodeQName :: T.Text -> Either T.Text QName
decodeQName txt = do
  let (lib, txt') = second T.tail $ T.breakOn ";" txt
      (mod, name) = first T.init $ T.breakOnEnd "." txt'
  when (T.null mod || T.null name) do
    throwError $ "Bad QName: " <> txt
  pure $ QName (coerce lib) (coerce mod) (coerce name)

encodeQName' :: QName' -> T.Text
encodeQName' (QName' m x) = coerce m <> "." <> coerce x

decodeQName' :: T.Text -> Either T.Text QName'
decodeQName' txt = do
  let (mod, name) = first T.init $ T.breakOnEnd "." txt
  when (T.null mod || T.null name) do
    throwError $ "Bad QName: " <> txt
  pure $ QName' (coerce mod) (coerce name)

nonNullQName'Enc :: Encoders.NullableOrNot Encoders.Value QName'
nonNullQName'Enc = Encoders.nonNullable $ encodeQName' >$< Encoders.text

nonNullQNameDec :: Decoders.NullableOrNot Decoders.Value QName
nonNullQNameDec = Decoders.nonNullable $ Decoders.refine decodeQName Decoders.text

encodeDefKind :: DefKind -> T.Text
encodeDefKind = \case
  DKPostulate -> "Postulate"
  DKFunction -> "Function"
  DKDatatype -> "Datatype"
  DKRecord -> "Record"
  DKConstructor -> "Constructor"
  DKPrimitive -> "Primitive"

decodeDefKind :: T.Text -> Either T.Text DefKind
decodeDefKind = \case
  "Postulate" -> pure DKPostulate
  "Function" -> pure DKFunction
  "Datatype" -> pure DKDatatype
  "Record" -> pure DKRecord
  "Constructor" -> pure DKConstructor
  "Primitive" -> pure DKPrimitive
  txt -> throwError $ "Bad DefKind: " <> txt

nonNullDefKindDec :: Decoders.NullableOrNot Decoders.Value DefKind
nonNullDefKindDec = Decoders.nonNullable $ Decoders.refine decodeDefKind Decoders.text

encodeTerm :: Term -> BS.ByteString
encodeTerm = flat

decodeTerm :: BS.ByteString -> Either T.Text Term
decodeTerm bin =
  unflat bin ??% \exn ->
    "Bad flat binary: " <> T.pack (displayException exn)

nonNullTermDec :: Decoders.NullableOrNot Decoders.Value Term
nonNullTermDec = Decoders.nonNullable $ Decoders.refine decodeTerm Decoders.bytea

encodePolymorphic :: Polymorphic -> T.Text
encodePolymorphic = \case
  Monomorphic -> "Monomorphic"
  Polymorphic -> "Polymorphic"

nonNullPolymorphicEnc :: Encoders.NullableOrNot Encoders.Value Polymorphic
nonNullPolymorphicEnc = Encoders.nonNullable $ encodePolymorphic >$< Encoders.text

encodeResultHeadTag :: ResultHead n -> T.Text
encodeResultHeadTag = \case
  RHTop {} -> "Top"
  RHU -> "U"
  RHVar -> "Var"
  RHSigma -> "Sigma"
  RHProj1 -> "Proj1"
  RHProj2 -> "Proj2"

encodeResultHeadTop :: ResultHead QName -> Maybe T.Text
encodeResultHeadTop = \case
  RHTop name -> Just $ encodeQName name
  _ -> Nothing

nonNullResultHeadTagEnc :: Encoders.NullableOrNot Encoders.Value (ResultHead n)
nonNullResultHeadTagEnc = Encoders.nonNullable $ encodeResultHeadTag >$< Encoders.text

--------------------------------------------------------------------------------
-- Build operation

-- | 'Fresh' discards the database content. 'Resume' keeps every module whose
-- indexing completed, provided the settings are unchanged. 'ResumeAccepting'
-- also accepts the listed older forms of the settings and replaces them.
data BuildMode
  = Fresh
  | -- | Resume an index built with the same settings.
    Resume
  | -- | Also resume an index whose stored settings have this prefix.
    ResumeAccepting T.Text
  deriving stock (Eq, Show)

-- | Resuming was requested, but the database was built with other settings
-- (or by a version of Aegle that did not record them).
newtype SettingsChanged = SettingsChanged (Maybe T.Text)
  deriving stock (Show)

instance Exception SettingsChanged where
  displayException (SettingsChanged stored) =
    unlines
      [ "Cannot resume: the database was built with different index settings.",
        "Stored settings: " <> maybe "(none)" T.unpack stored,
        "Use a separate database to preserve this index. Only --fresh discards it."
      ]

-- | Prepare the database and return the completely indexed modules with
-- their fingerprints. @settings@ describes everything besides module
-- fingerprints that affects the database content.
prepareBuild :: Connection -> BuildMode -> T.Text -> IO (M.Map SourceModule T.Text)
prepareBuild conn mode settings = case mode of
  Fresh -> orThrow $ flip run conn $ transactionNoRetry ReadCommitted Write do
    Tx.sql "TRUNCATE library_items, exports, indexed_modules, module_metadata, module_problems, indexed_libraries, index_run RESTART IDENTITY;"
    Tx.statement settings storeSettings
    pure mempty
  Resume -> resumeWith (const False)
  ResumeAccepting prefix -> resumeWith (prefix `T.isPrefixOf`)
  where
    -- A legacy index has no module fingerprints. Never certify its rows
    -- from the current source tree or delete them during final cleanup.
    resumeWith previous = do
      accepted <- orThrow $ flip run conn $ transactionNoRetry ReadCommitted Write do
        Tx.sql "LOCK TABLE index_settings IN EXCLUSIVE MODE"
        stored <- Tx.statement () loadSettings
        compatible <- case stored of
          Just old -> pure (old == settings || previous old)
          Nothing -> Tx.statement () emptyIndex
        if compatible
          then do
            unless (stored == Just settings) $ Tx.statement settings storeSettings
            Right <$> Tx.statement () loadIndexedModules
          else pure (Left (SettingsChanged stored))
      either throwIO pure accepted

emptyIndex :: Statement () Bool
emptyIndex =
  [singletonStatement|
    SELECT (NOT EXISTS (SELECT FROM library_items)
        AND NOT EXISTS (SELECT FROM exports)
        AND NOT EXISTS (SELECT FROM indexed_modules)) :: boolean
  |]

storeSettings :: Statement T.Text ()
storeSettings =
  [resultlessStatement|
    INSERT INTO index_settings (settings) VALUES ($1 :: text)
    ON CONFLICT (id) DO UPDATE SET settings = EXCLUDED.settings
  |]

loadSettings :: Statement () (Maybe T.Text)
loadSettings =
  [maybeStatement|
    SELECT settings :: text FROM index_settings
  |]

loadIndexedModules :: Statement () (M.Map SourceModule T.Text)
loadIndexedModules =
  refineResult
    decodeSourceModuleMap
    [vectorStatement|
      SELECT source_module :: text, fingerprint :: text FROM indexed_modules
    |]

-- | A library that was completely indexed before is missing from the
-- configuration, so the final cleanup would delete it.
newtype LibrariesRemoved = LibrariesRemoved [LibName]
  deriving stock (Show)

instance Exception LibrariesRemoved where
  displayException (LibrariesRemoved libs) =
    unlines
      [ "Cannot resume: these indexed libraries are not configured: "
          <> T.unpack (T.intercalate ", " (coerce libs)),
        "Add them to the configuration, or use a separate database. Only --fresh discards them."
      ]

-- | Start a run that indexes the given libraries: mark every library
-- incomplete and the final cleanup unconfirmed. Throws 'LibrariesRemoved',
-- changing nothing, if a completely indexed library is not among them.
-- Call after 'prepareBuild'.
beginRun :: Connection -> [LibName] -> IO ()
beginRun conn configured = do
  removed <- orThrow $ flip run conn $ transaction ReadCommitted Write do
    Tx.sql "LOCK TABLE indexed_libraries IN EXCLUSIVE MODE"
    removed <-
      Tx.statement
        (V.fromList (coerce configured))
        [vectorStatement|
          SELECT library :: text FROM indexed_libraries
          WHERE NOT (library = ANY ($1 :: text[]))
          ORDER BY 1
        |]
    when (V.null removed) do
      Tx.sql
        """
        UPDATE indexed_libraries SET complete = false;
        INSERT INTO index_run (cleaned_up_at) VALUES (NULL)
        ON CONFLICT (id) DO UPDATE SET cleaned_up_at = NULL;
        """
    pure removed
  unless (V.null removed) do
    throwIO $ LibrariesRemoved $ coerce $ V.toList removed

loadModuleMetadata :: Connection -> IO (M.Map SourceModule T.Text)
loadModuleMetadata conn =
  orThrow $ flip run conn $ statement () $
    refineResult
      decodeSourceModuleMap
      [vectorStatement|
        SELECT source_module :: text, metadata :: text FROM module_metadata
      |]

saveModuleMetadata :: Connection -> SourceModule -> T.Text -> IO ()
saveModuleMetadata conn source metadata =
  orThrow $ flip run conn $
    statement
      (encodeSourceModule source, metadata)
      [resultlessStatement|
        INSERT INTO module_metadata (source_module, metadata)
        VALUES ($1 :: text, $2 :: text)
        ON CONFLICT (source_module) DO UPDATE SET metadata = EXCLUDED.metadata
      |]

clearModuleProblems :: Connection -> LibName -> IO ()
clearModuleProblems conn library =
  orThrow $ flip run conn $
    statement
      (coerce library)
      [resultlessStatement|
        DELETE FROM module_problems WHERE split_part(source_module, ';', 1) = $1 :: text
      |]

saveModuleProblem :: Connection -> SourceModule -> T.Text -> T.Text -> T.Text -> IO ()
saveModuleProblem conn source kind phase detail =
  orThrow $ flip run conn $
    statement
      (encodeSourceModule source, kind, phase, detail)
      [resultlessStatement|
        INSERT INTO module_problems (source_module, kind, phase, detail)
        VALUES ($1 :: text, $2 :: text, $3 :: text, $4 :: text)
        ON CONFLICT (source_module) DO UPDATE
          SET kind = EXCLUDED.kind, phase = EXCLUDED.phase,
              detail = EXCLUDED.detail, recorded_at = now()
      |]

-- | In one transaction, delete the modules of the library that are not listed
-- and mark the library complete, unless some module of it has a problem.
finishLibrary :: Connection -> LibName -> [SourceModule] -> IO ()
finishLibrary conn library modules =
  orThrow $ flip run conn $ transaction ReadCommitted Write do
    Tx.statement
      (coerce library, V.fromList (map encodeSourceModule modules))
      [resultlessStatement|
        WITH
          i AS (
            DELETE FROM library_items
            WHERE split_part(source_module, ';', 1) = $1 :: text
              AND NOT (source_module = ANY ($2 :: text[]))),
          e AS (
            DELETE FROM exports
            WHERE split_part(source_module, ';', 1) = $1 :: text
              AND NOT (source_module = ANY ($2 :: text[]))),
          m AS (
            DELETE FROM module_metadata
            WHERE split_part(source_module, ';', 1) = $1 :: text
              AND NOT (source_module = ANY ($2 :: text[])))
        DELETE FROM indexed_modules
        WHERE split_part(source_module, ';', 1) = $1 :: text
          AND NOT (source_module = ANY ($2 :: text[]))
      |]
    Tx.statement
      (coerce library)
      [resultlessStatement|
        INSERT INTO indexed_libraries (library, complete)
        SELECT $1 :: text, NOT EXISTS (
          SELECT FROM module_problems WHERE split_part(source_module, ';', 1) = $1 :: text)
        ON CONFLICT (library) DO UPDATE SET complete = EXCLUDED.complete
      |]

encodeSourceModule :: SourceModule -> T.Text
encodeSourceModule (SourceModule l m) = coerce l <> ";" <> coerce m

decodeSourceModule :: T.Text -> Either T.Text SourceModule
decodeSourceModule txt = case T.breakOn ";" txt of
  (l, m) | not (T.null l), Just (_, m) <- T.uncons m, not (T.null m) ->
    pure $ SourceModule (coerce l) (coerce m)
  _ -> throwError $ "Bad source module: " <> txt

decodeSourceModuleMap :: V.Vector (T.Text, T.Text) -> Either T.Text (M.Map SourceModule T.Text)
decodeSourceModuleMap = fmap M.fromList . traverse (bitraverse decodeSourceModule pure) . V.toList

-- Inspect old dumps as well as current databases. Avoid selecting columns
-- introduced by a migration until the corresponding tables exist.
indexStatus :: Connection -> IO [T.Text]
indexStatus conn = orThrow $ flip run conn $ transactionNoRetry RepeatableRead Read do
  (items, resumable) <- Tx.statement () [singletonStatement|
    SELECT (to_regclass('library_items') IS NOT NULL AND to_regclass('exports') IS NOT NULL) :: boolean,
           (to_regclass('indexed_modules') IS NOT NULL AND to_regclass('index_settings') IS NOT NULL) :: boolean
    |]
  if not items then pure ["No Aegle index tables found."] else do
    counts <- Tx.statement () [vectorStatement|
      SELECT (split_part(canonical_name, ';', 1) || ': ' || count(*) || ' declarations') :: text
      FROM library_items GROUP BY split_part(canonical_name, ';', 1) ORDER BY 1
      |]
    exports <- Tx.statement () [singletonStatement|
      SELECT (count(*) || ' exports') :: text FROM exports
      |]
    details <- if not resumable
      then pure ["Legacy schema. Module completion is unknown."]
      else do
        settings <- Tx.statement () loadSettings
        missing <- Tx.statement () [singletonStatement|
          SELECT (count(*) || ' declarations without a module fingerprint') :: text
          FROM library_items i LEFT JOIN indexed_modules m USING (source_module)
          WHERE m.fingerprint IS NULL
          |]
        tracked <- Tx.statement () [singletonStatement|
          SELECT (to_regclass('module_metadata') IS NOT NULL
              AND to_regclass('indexed_libraries') IS NOT NULL
              AND to_regclass('index_run') IS NOT NULL) :: boolean
          |]
        libraries <- if tracked then libraryStatus else
          V.toList <$> Tx.statement () [vectorStatement|
            SELECT (split_part(source_module, ';', 1) || ': ' || count(*) || ' fingerprinted modules') :: text
            FROM indexed_modules GROUP BY split_part(source_module, ';', 1) ORDER BY 1
            |]
        recorded <- Tx.statement () [singletonStatement|
          SELECT (to_regclass('module_problems') IS NOT NULL) :: boolean
          |]
        problems <- if not recorded then pure [] else
          V.toList <$> Tx.statement () [vectorStatement|
            SELECT (kind || ' (' || phase || ') ' || source_module || ': ' || left(regexp_replace(detail, '\\s+', ' ', 'g'), 200)) :: text
            FROM module_problems ORDER BY kind DESC, source_module
            |]
        pure $ ["Resumable schema. Settings " <> maybe "absent." (const "recorded.") settings, missing]
          <> libraries
          <> problems
    pure (V.toList counts <> [exports] <> details)

-- | Completion and module counts per library, and the state of the final
-- cleanup. Requires the tables of the latest migration.
libraryStatus :: Tx.Transaction [T.Text]
libraryStatus = do
  libraries <- Tx.statement () [vectorStatement|
    SELECT (library
        || (CASE WHEN bool_or(complete) THEN ': complete, ' ELSE ': incomplete, ' END)
        || sum(fingerprinted) || ' fingerprinted modules, '
        || sum(collected) || ' collected modules') :: text
    FROM (
      SELECT split_part(source_module, ';', 1) AS library, false AS complete, 1 AS fingerprinted, 0 AS collected
      FROM indexed_modules
      UNION ALL
      SELECT split_part(source_module, ';', 1), false, 0, 1 FROM module_metadata
      UNION ALL
      SELECT library, complete, 0, 0 FROM indexed_libraries
    ) AS s
    GROUP BY library ORDER BY library
    |]
  confirmed <- Tx.statement () [singletonStatement|
    SELECT EXISTS (SELECT FROM index_run WHERE cleaned_up_at IS NOT NULL) :: boolean
    |]
  pure $ V.toList libraries
    <> ["Final cleanup of the last run: " <> if confirmed then "confirmed." else "not confirmed."]

-- | Each module is written in one transaction together with its completion
-- record, replacing rows from an earlier indexing of the same module, also one
-- from the same run. Modules not seen in this run are deleted at the end, in
-- one transaction with the view refresh and the cleanup confirmation.
newDbBuilder :: Connection -> DbBuilder IO HealthCheck
newDbBuilder conn = Foldl.FoldM (writeModule conn) (pure S.empty) done
  where
    done seen = orThrow $ flip run conn do
      transaction ReadCommitted Write do
        Tx.statement (V.fromList (S.toList seen)) deleteOtherModules
        Tx.sql
          """
          REFRESH MATERIALIZED VIEW exports_unqual;
          REFRESH MATERIALIZED VIEW exports_qual;
          INSERT INTO index_run (cleaned_up_at) VALUES (now())
          ON CONFLICT (id) DO UPDATE SET cleaned_up_at = now();
          """
      healthCheck

-- | Write the given modules and leave all others as they are.
newModuleBuilder :: Connection -> DbBuilder IO ()
newModuleBuilder conn = Foldl.FoldM step (pure False) done
  where
    step changed fragment = (changed || isJust fragment.content) <$ writeModule conn mempty fragment
    done changed = when changed $ orThrow $ flip run conn $ transaction ReadCommitted Write $ Tx.sql
      """
      REFRESH MATERIALIZED VIEW exports_unqual;
      REFRESH MATERIALIZED VIEW exports_qual;
      """

-- | Replace the data of one module, and remember that it was seen.
writeModule :: Connection -> S.Set T.Text -> ModuleFragment -> IO (S.Set T.Text)
writeModule conn seen ModuleFragment {..} = do
  let key = encodeSourceModule source
  for_ content \LibraryFragment {..} ->
    orThrow $ flip run conn $ transaction ReadCommitted Write do
      Tx.statement key deleteModule
      Tx.statement (key, definitions) insertManyDefinitions
      Tx.statement (key, exports) insertManyExports
      Tx.statement (key, fingerprint) recordIndexedModule
      Tx.statement key [resultlessStatement|DELETE FROM module_problems WHERE source_module = $1 :: text|]
  pure $! S.insert key seen

-- | Wait until no other process writes to the index. The lock is released when
-- the connection closes.
lockForIndexing :: Connection -> IO ()
lockForIndexing conn =
  orThrow $ flip run conn $ statement () [resultlessStatement|SELECT pg_advisory_lock(7234510) :: text|]

deleteModule :: Statement T.Text ()
deleteModule =
  [resultlessStatement|
    WITH
      i AS (DELETE FROM library_items WHERE source_module = $1 :: text),
      e AS (DELETE FROM exports WHERE source_module = $1 :: text)
    DELETE FROM indexed_modules WHERE source_module = $1 :: text
  |]

-- | Delete everything from modules outside the given set, including rows
-- without a source module.
deleteOtherModules :: Statement (V.Vector T.Text) ()
deleteOtherModules =
  [resultlessStatement|
    WITH
      i AS (
        DELETE FROM library_items
        WHERE source_module IS NULL OR NOT (source_module = ANY ($1 :: text[]))),
      e AS (
        DELETE FROM exports
        WHERE source_module IS NULL OR NOT (source_module = ANY ($1 :: text[]))),
      m AS (
        DELETE FROM module_metadata WHERE NOT (source_module = ANY ($1 :: text[]))),
      p AS (
        DELETE FROM module_problems WHERE NOT (source_module = ANY ($1 :: text[])))
    DELETE FROM indexed_modules WHERE NOT (source_module = ANY ($1 :: text[]))
  |]

recordIndexedModule :: Statement (T.Text, T.Text) ()
recordIndexedModule =
  [resultlessStatement|
    INSERT INTO indexed_modules (source_module, fingerprint)
    VALUES ($1 :: text, $2 :: text)
  |]

insertManyDefinitions :: Statement (T.Text, [Definition]) ()
insertManyDefinitions = lmap (\(key, defs) -> addKey key (encodeDefinitions defs)) do
  [resultlessStatement|
    INSERT INTO library_items
      ( canonical_name
      , kind
      , signature
      , original_signature
      , body
      , arity
      , arity_has_var
      , polymorphic
      , result_head
      , result_head_top
      , module_name
      , position
      , copy_of
      , constants
      , source_module )
    SELECT a, b, c, d, e, f, g, h, i, j, k, l, m, string_to_array(n, ' '), $15 :: text FROM UNNEST
      ( $1 :: text[]
      , $2 :: text[] :: kind[]
      , $3 :: bytea[]
      , $4 :: bytea[]
      , $5 :: bytea?[]
      , $6 :: int2[]
      , $7 :: boolean[]
      , $8 :: text[] :: polymorphic[]
      , $9 :: text[] :: result_head[]
      , $10 :: text?[]
      , $11 :: text[]
      , $12 :: int[]
      , $13 :: text?[]
      , $14 :: text[] ) AS u (a, b, c, d, e, f, g, h, i, j, k, l, m, n)
  |]
  where
    encodeDefinitions = unzip14 . V.map (adapt . encodeDefinition) . V.fromList
    addKey key (a, b, c, d, e, f, g, h, i, j, k, l, m, n) = (a, b, c, d, e, f, g, h, i, j, k, l, m, n, key)
    adapt DbLibraryItemRow {..} =
      ( canonicalName,
        kind,
        signature,
        originalSignature,
        body,
        arity,
        arityHasVar,
        polymorphic,
        resultHead,
        resultHeadTop,
        moduleName,
        position,
        copyOf,
        constantNames
      )

insertManyExports :: Statement (T.Text, [Export]) ()
insertManyExports = lmap (\(key, exports) -> with key (encodeExports exports)) do
  [resultlessStatement|
    INSERT INTO exports
      ( canonical_name
      , export_as_qual
      , export_as_qual_
      , export_as_unqual
      , source_module )
    SELECT *, $5 :: text FROM UNNEST
      ( $1 :: text[]
      , $2 :: text[]
      , $3 :: text[]
      , $4 :: text[] )
  |]
  where
    encodeExports = V.unzip4 . V.map (adapt . encodeExport) . V.fromList
    with key (a, b, c, d) = (a, b, c, d, key)
    adapt DbExportRow {..} =
      ( canonicalName,
        exportAsQual,
        exportAsQual',
        exportAsUnqual
      )

encodeDefinition :: Definition -> DbLibraryItemRow
encodeDefinition def = DbLibraryItemRow {..}
  where
    canonicalName = encodeQName def.name
    kind = encodeDefKind def.kind
    signature = encodeTerm def.signature
    originalSignature = encodeTerm def.originalSignature
    body = encodeTerm <$> def.body
    arity = fromIntegral def.feature.arity.arity
    arityHasVar = def.feature.arity.hasVar
    polymorphic = encodePolymorphic def.feature.polymorphic
    resultHead = encodeResultHeadTag def.feature.resultHead
    resultHeadTop = encodeResultHeadTop def.feature.resultHead
    moduleName = coerce def.moduleName
    position = fromIntegral def.position
    copyOf = encodeQName <$> def.copyOf
    constantNames = encodeConstants def.originalSignature

encodeExport :: Export -> DbExportRow
encodeExport export = DbExportRow {..}
  where
    canonicalName = encodeQName export.canonicalName
    exportAsQual = encodeQName export.exportAs
    exportAsQual' = encodeQName' (ignoreLibName export.exportAs)
    exportAsUnqual = coerce export.exportAs.name

-- Health check

healthCheck :: Session HealthCheck
healthCheck = do
  danglingExports <- statement () loadDanglingExports
  pure HealthCheck {..}

newtype HealthCheck = HealthCheck
  { danglingExports :: V.Vector DanglingExport
  }

data DanglingExport = DanglingExport
  { exportAsQual :: QName,
    canonicalName :: QName
  }

loadDanglingExports :: Statement () (V.Vector DanglingExport)
loadDanglingExports =
  refineResult
    (traverse $ fmap (uncurry DanglingExport) . bitraverse decodeQName decodeQName)
    [vectorStatement|
      SELECT e.export_as_qual :: text, e.canonical_name :: text
      FROM exports e
      WHERE NOT EXISTS (
        SELECT 1
        FROM library_items i
        WHERE i.canonical_name = e.canonical_name
      )
    |]

--------------------------------------------------------------------------------
-- Export

data ExportedItem = ExportedItem
  { canonicalName :: QName,
    kind :: DefKind,
    signature :: Term,
    originalSignature :: Term,
    transparent :: Bool,
    moduleName :: T.Text,
    position :: Int,
    sourceModule :: Maybe T.Text
  }

-- | All library items, in insertion order.
exportItems :: Connection -> IO (V.Vector ExportedItem)
exportItems conn = orThrow $ flip run conn $ statement () $ Statement sqlText mempty decoder True
  where
    sqlText =
      "SELECT canonical_name, kind :: text, signature, original_signature, body IS NOT NULL, module_name, position, source_module FROM library_items ORDER BY id"
    decoder = Decoders.rowVector do
      canonicalName <- Decoders.column nonNullQNameDec
      kind <- Decoders.column nonNullDefKindDec
      signature <- Decoders.column nonNullTermDec
      originalSignature <- Decoders.column nonNullTermDec
      transparent <- Decoders.column (Decoders.nonNullable Decoders.bool)
      moduleName <- Decoders.column (Decoders.nonNullable Decoders.text)
      position <- Decoders.column (Decoders.nonNullable (fromIntegral <$> Decoders.int4))
      sourceModule <- Decoders.column (Decoders.nullable Decoders.text)
      pure ExportedItem {..}

--------------------------------------------------------------------------------
-- Read operation

newDbReader ::
  (Exception (Executor.Error a), Executor.Executor a) =>
  a -> DbReader IO
newDbReader exe =
  DbReader
    { resolveNames = resolveNames exe,
      loadCandidates = loadCandidates exe
    }

resolveNames ::
  (Traversable t, Exception (Executor.Error a), Executor.Executor a) =>
  a -> t PQName -> IO (t [Referent])
resolveNames exe names = do
  let names' = toList names
      (qualNames, unqualNames) = partitionEithers $ pqNameToEither <$> names'
  -- TODO: Better exception handling
  (resolQual, resolUnqual) <- orThrow $ Executor.execute exe $ pipeline do
    liftA2
      (,)
      do Pipeline.statement qualNames loadReferentQual
      do Pipeline.statement unqualNames loadReferentUnqual
  pure $! flip fmapDefault names \case
    Qual m x -> M.findWithDefault [] (QName' m x) resolQual
    Unqual x -> M.findWithDefault [] x resolUnqual

loadReferentQual :: Statement [QName'] (M.Map QName' [Referent])
loadReferentQual = lmap encodeQNames $ refineResult decodeReferents do
  [foldStatement|
    SELECT e.export_as_qual_ :: text, e.canonical_name :: text, i.body :: bytea?
    FROM library_items i
    JOIN exports_qual e
      ON i.canonical_name = e.canonical_name
    WHERE e.export_as_qual_ = ANY($1 :: text[])
  |]
    groupReferents
  where
    encodeQNames = V.map encodeQName' . V.fromList
    decodeReferents =
      traverse (traverse decodeReferent)
        . M.mapKeysMonotonic (fromRight (impossible "loadReferentQual.decodeReferents") . decodeQName')
    groupReferents =
      lmap (\(exportAs, canonName, body) -> (exportAs, (canonName, body))) do
        Foldl.foldByKeyMap Foldl.list

loadReferentUnqual :: Statement [Name] (M.Map Name [Referent])
loadReferentUnqual = lmap encodeNames $ refineResult decodeReferents do
  [foldStatement|
    SELECT e.export_as_unqual :: text, e.canonical_name :: text, i.body :: bytea?
    FROM library_items i
    JOIN exports_unqual e
      ON i.canonical_name = e.canonical_name
    WHERE e.export_as_unqual = ANY($1 :: text[])
  |]
    groupReferents
  where
    encodeNames = coerce @_ @(V.Vector T.Text) . V.fromList
    decodeReferents = traverse (traverse decodeReferent)
    groupReferents =
      lmap (\(exportAs, canonName, body) -> (coerce exportAs, (canonName, body))) do
        Foldl.foldByKeyMap Foldl.list

decodeReferent :: (T.Text, Maybe BS.ByteString) -> Either T.Text Referent
decodeReferent (canonicalName, body) = do
  canonicalName <- decodeQName canonicalName
  body <- traverse decodeTerm body
  pure $! Referent {..}

loadCandidates ::
  (Exception (Executor.Error a), Executor.Executor a) =>
  a -> [T.Text] -> [Compat (FilterFeature PQName)] -> IO [LibraryItem]
loadCandidates exe names compats = case NE.nonEmpty compats of
  Nothing -> pure []
  Just compats -> loadCandidatesNE exe names compats

loadCandidatesNE ::
  (Exception (Executor.Error a), Executor.Executor a) =>
  a -> [T.Text] -> NE.NonEmpty (Compat (FilterFeature PQName)) -> IO [LibraryItem]
loadCandidatesNE a names compats =
  -- TODO: Better exception handling
  orThrow $ Executor.execute a do
    statement () $ dynamicallyParameterized snippet itemRows False
  where
    snippet =
      """
      SELECT
        i.canonical_name,
        i.kind,
        i.signature,
        i.original_signature,
        COALESCE (e.reexported_as, '{}') :: text[] AS reexported_as,
        i.module_name,
        i.position,
        i.copy_of
      FROM library_items i
      LEFT JOIN (
        SELECT
          canonical_name,
          array_agg(DISTINCT export_as_qual)
            FILTER (
              WHERE export_as_qual IS NOT NULL
                AND export_as_qual <> canonical_name
            ) AS reexported_as
        FROM exports_qual
        GROUP BY canonical_name
      ) e
        ON e.canonical_name = i.canonical_name
      WHERE
      """
        <> parS (featuresSnippet compats)
        <> namesSnippet names

    namesSnippet names = case NE.nonEmpty names of
      Nothing -> mempty
      Just names ->
        """
        AND EXISTS (
          SELECT 1
          FROM exports_unqual eu
          WHERE
            eu.canonical_name = i.canonical_name AND
        """
          <> andS (nameSnippet <$> names)
          <> ")"

    nameSnippet name =
      "STRPOS(eu.export_as_unqual, "
        <> Snippet.param @T.Text name
        <> ") > 0"

    featuresSnippet = orS . fmap featureSnippet

    featureSnippet FilterFeatureCompat {..} =
      andS $
        aritySnippet arity
          NE.:| catMaybes
            [ polymorphicSnippet polymorphic,
              resultHeadSnippet resultHead
            ]

    polymorphicSnippet = \case
      AnyPoly -> Nothing
      IsPoly ->
        Just $
          "polymorphic = "
            <> parS
              ( do
                  Snippet.encoderAndParam nonNullPolymorphicEnc Polymorphic
                    <> " :: polymorphic"
              )

    aritySnippet = \case
      HasVar -> "arity_has_var"
      HasVarOrGe arity ->
        orS
          [ "arity_has_var",
            "arity >= " <> Snippet.param @Int16 (fromIntegral arity)
          ]

    resultHeadSnippet = \case
      IsVar -> Just isVar
      IsVarOrU -> Just $ isVarOr RHU
      IsVarOrSigma -> Just $ isVarOr RHSigma
      IsVarOrProj1 -> Just $ isVarOr RHProj1
      IsVarOrProj2 -> Just $ isVarOr RHProj2
      IsVarOrTop n -> Just $ orS [isVar, isTop n]
      where
        enc rh =
          parS $
            Snippet.encoderAndParam nonNullResultHeadTagEnc rh
              <> " :: result_head"

        var = enc RHVar
        isVar = "result_head = " <> var
        isVarOr rh = "result_head IN " <> listS [var, enc rh]
        isTop n =
          andS
            [ "result_head = " <> enc (RHTop ()),
              "result_head_top IN " <> topSnippet n
            ]

    topSnippet = \case
      Qual m x ->
        parS $
          """
          SELECT canonical_name FROM exports_qual
          WHERE export_as_qual_ =
          """
            <> Snippet.encoderAndParam nonNullQName'Enc (QName' m x)
      Unqual x ->
        parS $
          """
          SELECT canonical_name FROM exports_unqual
          WHERE export_as_unqual =
          """
            <> Snippet.param @T.Text (coerce x)

itemRows :: Decoders.Result [LibraryItem]
itemRows = Decoders.rowList do
  canonicalName <- Decoders.column nonNullQNameDec
  kind <- Decoders.column nonNullDefKindDec
  signature <- Decoders.column nonNullTermDec
  originalSignature <- Decoders.column nonNullTermDec
  reexportedAs <- Decoders.column $ Decoders.nonNullable $ Decoders.listArray nonNullQNameDec
  moduleName <- Decoders.column $ Decoders.nonNullable $ coerce Decoders.text
  position <- Decoders.column $ Decoders.nonNullable $ fromIntegral <$> Decoders.int4
  copyOf <- Decoders.column $ Decoders.nullable $ Decoders.refine decodeQName Decoders.text
  pure $! LibraryItem {..}


-- Match exact names, including re-exports. A name without a dot matches the
-- last component. Use the base table so that
-- completed modules are visible even before the final view refresh.
lookupItems :: Connection -> T.Text -> Maybe T.Text -> Int -> IO [LibraryItem]
lookupItems conn name library limit =
  orThrow $ flip run conn $ statement () $ dynamicallyParameterized sql itemRows False
  where
    qualified = T.any (== '.') name
    sql =
      """
      SELECT i.canonical_name, i.kind, i.signature, i.original_signature,
             ARRAY[]::text[], i.module_name, i.position, i.copy_of
      FROM library_items i
      WHERE (
      """
      <> (if qualified then "split_part(i.canonical_name, ';', 2)" else "substring(i.canonical_name FROM '[^.]*$')")
      <> " = "
      <> Snippet.param name
      <> " OR i.canonical_name = ANY (ARRAY(SELECT canonical_name FROM exports WHERE "
      <> (if qualified then "export_as_qual_ = " else "export_as_unqual = ")
      <> Snippet.param name <> ")))" -- with IN (SELECT ...) PostgreSQL would read the whole table
      <> foldMap (\lib -> " AND split_part(i.canonical_name, ';', 1) = " <> Snippet.param lib) library
      <> " ORDER BY i.canonical_name, i.module_name, i.position, i.id LIMIT "
      <> Snippet.param (fromIntegral limit :: Int64)

-- | How many indexed modules import each of the given modules.
moduleImporters :: Connection -> [T.Text] -> IO (M.Map T.Text Int64)
moduleImporters conn modules =
  fmap (M.fromList . V.toList) . orThrow $ flip run conn $
    statement
      (V.fromList modules)
      [vectorStatement|
        SELECT m :: text, count(*) :: int8
        FROM unnest($1 :: text[]) AS m
        JOIN module_metadata ON position('"' || m || '"' IN metadata) > 0
        GROUP BY m
      |]

-- | The declarations whose statement mentions one of the given constants,
-- written @Module.name@, in insertion order, at most @limit@. A name may be a
-- re-export or a module copy; statements mention the definition it stands for.
statementUsers :: Connection -> [T.Text] -> Maybe T.Text -> Int -> IO [QName]
statementUsers conn names library limit =
  orThrow $ flip run conn $ statement () $ dynamicallyParameterized sql (Decoders.rowList (Decoders.column nonNullQNameDec)) False
  where
    sql =
      "SELECT i.canonical_name FROM library_items i WHERE i.constants && ARRAY("
        <> "SELECT split_part(coalesce(d.copy_of, d.canonical_name), ';', 2) FROM library_items d"
        <> " WHERE split_part(d.canonical_name, ';', 2) = ANY ("
        <> Snippet.param names
        <> ") OR d.canonical_name = ANY (ARRAY(SELECT canonical_name FROM exports WHERE export_as_qual_ = ANY ("
        <> Snippet.param names
        <> "))))"
        <> foldMap (\lib -> " AND split_part(i.canonical_name, ';', 1) = " <> Snippet.param lib) library
        <> " ORDER BY i.id LIMIT "
        <> Snippet.param (fromIntegral limit :: Int64)

-- | The names that contain one of the given parts between underscores, with
-- the module that exports them and the definition that statements mention.
-- A name without underscores is its own only part.
namesWithParts :: Connection -> [T.Text] -> IO [(T.Text, T.Text, QName)]
namesWithParts conn parts =
  orThrow $ flip run conn $ statement () $ dynamicallyParameterized sql rows False
  where
    sql =
      "SELECT DISTINCT e.export_as_unqual, e.export_as_qual_, coalesce(i.copy_of, e.canonical_name)"
        <> " FROM exports e LEFT JOIN library_items i ON i.canonical_name = e.canonical_name"
        <> " WHERE string_to_array(e.export_as_unqual, '_') && "
        <> Snippet.param parts
        <> " UNION SELECT substring(canonical_name FROM '[^.]*$'), split_part(canonical_name, ';', 2), coalesce(copy_of, canonical_name)"
        <> " FROM library_items WHERE string_to_array(substring(canonical_name FROM '[^.]*$'), '_') && "
        <> Snippet.param parts
        -- a constructor is also in the module around its type
        <> " UNION SELECT substring(canonical_name FROM '[^.]*$'), "
        <> outsideType
        <> ", coalesce(copy_of, canonical_name) FROM library_items WHERE kind = 'Constructor' AND string_to_array(substring(canonical_name FROM '[^.]*$'), '_') && "
        <> Snippet.param parts
    rows = Decoders.rowList do
      (,,)
        <$> Decoders.column (Decoders.nonNullable Decoders.text)
        <*> (modulePart <$> Decoders.column (Decoders.nonNullable Decoders.text))
        <*> Decoders.column nonNullQNameDec
    modulePart = T.dropEnd 1 . fst . T.breakOnEnd "."

-- | The modules whose name contains all of the words, and the names that contain
-- one of them, shortest first and at most @limit@ of each. Case is ignored.
namesContaining :: Connection -> Int64 -> [T.Text] -> IO ([T.Text], [T.Text])
namesContaining conn limit wanted =
  orThrow $ flip run conn $ (,) <$> statement params modules <*> statement params declared
  where
    params = (V.fromList (T.toLower <$> wanted), limit)
    modules =
      V.toList
        <$> [vectorStatement|
          SELECT name :: text FROM (SELECT DISTINCT split_part(source_module, ';', 2) AS name FROM indexed_modules) AS m
          WHERE (SELECT bool_and(position(w IN lower(name)) > 0) FROM unnest($1 :: text[]) AS w)
          ORDER BY length(name), name LIMIT ($2 :: int8)
        |]
    declared =
      V.toList
        <$> [vectorStatement|
          SELECT name :: text FROM (SELECT DISTINCT export_as_unqual AS name FROM exports) AS e
          WHERE (SELECT bool_or(position(w IN lower(name)) > 0) FROM unnest($1 :: text[]) AS w)
          ORDER BY length(name), name LIMIT ($2 :: int8)
        |]

-- | The names that a module exports.
moduleExports :: Connection -> T.Text -> IO [T.Text]
moduleExports conn m =
  orThrow $ flip run conn $ statement () $ dynamicallyParameterized sql rows False
  where
    sql =
      "SELECT DISTINCT export_as_unqual FROM exports WHERE export_as_qual_ = "
        <> Snippet.param (m <> ".")
        <> " || export_as_unqual UNION SELECT substring(canonical_name FROM '[^.]*$') FROM library_items WHERE kind = 'Constructor' AND "
        <> outsideType
        <> " = "
        <> Snippet.param (m <> ".")
        <> " || substring(canonical_name FROM '[^.]*$')"
    rows = Decoders.rowList (Decoders.column (Decoders.nonNullable Decoders.text))

-- | A constructor @M.D.c@ is also exported as @M.c@. The index stores the first
-- name; this expression computes the second.
outsideType :: Snippet.Snippet
outsideType = "regexp_replace(split_part(canonical_name, ';', 2), '[^.]+[.]([^.]+)$', '\\1')"

-- | Fold over the declarations whose statement, as written or unfolded, may
-- mention a name from each group of one of the given alternatives. The caller
-- must check the statements. The unfolded signature is not loaded: the field
-- @signature@ holds the original one. Statements of more than
-- 'maxStatementBytes' are left out: they are 2% of our index and most of its size.
foldStatements ::
  Connection ->
  -- | defining library
  Maybe T.Text ->
  -- | defining module, which may be inside the module of a file
  Maybe T.Text ->
  -- | substrings of the name
  [T.Text] ->
  NE.NonEmpty [[T.Text]] ->
  (a -> [LibraryItem] -> IO a) ->
  a ->
  IO a
foldStatements conn library inModule substrings alternatives step start = do
  -- One scan, without an order, finds the numbers of the rows: PostgreSQL
  -- can divide it between processes. The rows are then read in batches.
  found <- orThrow $ flip run conn $ statement () $ dynamicallyParameterized matching rowIds False
  foldM (\acc ids -> rowsOf ids >>= step acc) start (chunksOf 500 (sort found))
  where
    -- Decoding takes longer than reading, so it is left to the caller, who may
    -- do it concurrently.
    rowsOf ids = fmap (map getSolo) . orThrow $ flip run conn $ statement () $ dynamicallyParameterized (sql ids) decoder False
    chunksOf n xs = case splitAt n xs of
      ([], _) -> []
      (ys, zs) -> ys : chunksOf n zs
    rowIds = Decoders.rowList $ Decoders.column $ Decoders.nonNullable Decoders.int8
    decoder = Decoders.rowList do
      canonicalName <- Decoders.column nonNullQNameDec
      kind <- Decoders.column nonNullDefKindDec
      encoded <- Decoders.column $ Decoders.nonNullable Decoders.bytea
      moduleName <- Decoders.column $ Decoders.nonNullable $ coerce Decoders.text
      position <- Decoders.column $ Decoders.nonNullable $ fromIntegral <$> Decoders.int4
      copyOf <- Decoders.column $ Decoders.nullable $ Decoders.refine decodeQName Decoders.text
      let ~item =
            let originalSignature = either (impossible "foldStatements") id (unflat encoded)
             in LibraryItem {signature = originalSignature, reexportedAs = [], ..}
      pure (MkSolo item)
    sql ids =
      "SELECT i.canonical_name, i.kind, i.original_signature, i.module_name, i.position, i.copy_of"
        <> " FROM library_items i WHERE i.id = ANY ("
        <> Snippet.param (ids :: [Int64])
        <> ") ORDER BY i.id"
    matching =
      "SELECT i.id::int8 FROM library_items i WHERE "
        <> small "i.original_signature"
        <> foldMap (\lib -> " AND split_part(i.canonical_name, ';', 1) = " <> Snippet.param lib) library
        <> foldMap (\m -> " AND (i.module_name = " <> Snippet.param m <> " OR split_part(i.source_module, ';', 2) = " <> Snippet.param m <> ")") inModule
        <> foldMap (\x -> " AND position(" <> Snippet.param x <> " IN substring(i.canonical_name FROM '[^.]*$')) > 0") substrings
        <> " AND "
        <> parS (orS (mentions <$> alternatives))
    mentions groups = maybe "true" andS (NE.nonEmpty =<< traverse (fmap mentionsOne . NE.nonEmpty) groups)
    mentionsOne names =
      orS (contains "i.original_signature" <$> names)
        <> " OR "
        <> parS (small "i.signature" <> " AND " <> parS (orS (contains "i.signature" <$> names)))
    small column = "octet_length(" <> column <> ") <= " <> Snippet.param (fromIntegral maxStatementBytes :: Int64)
    contains :: Snippet.Snippet -> T.Text -> Snippet.Snippet
    contains column text = "position(" <> Snippet.param (BS.take 255 (T.encodeUtf8 text)) <> " IN " <> column <> ") > 0"

-- | The declarations whose statements are too large for 'foldStatements' and
-- contain a name from each group. Copies and examples are left out.
largeStatements :: Connection -> Maybe T.Text -> [[T.Text]] -> Int -> IO [QName]
largeStatements conn library groups limit =
  orThrow $ flip run conn $ statement () $ dynamicallyParameterized sql (Decoders.rowList (Decoders.column nonNullQNameDec)) False
  where
    sql =
      "SELECT canonical_name FROM library_items WHERE copy_of IS NULL AND position('Example' IN canonical_name) = 0 AND octet_length(original_signature) > "
        <> Snippet.param (fromIntegral maxStatementBytes :: Int64)
        <> foldMap (\lib -> " AND split_part(canonical_name, ';', 1) = " <> Snippet.param lib) library
        <> foldMap (\names -> " AND (false" <> foldMap (\x -> " OR position(" <> Snippet.param (BS.take 255 (T.encodeUtf8 x)) <> " IN original_signature) > 0") names <> ")") groups
        <> " ORDER BY octet_length(original_signature), canonical_name LIMIT "
        <> Snippet.param (fromIntegral limit :: Int64)

-- | The names of all declarations, without their modules.
declaredNames :: Connection -> IO [T.Text]
declaredNames conn = V.toList <$> orThrow (flip run conn $ statement () [vectorStatement|
  SELECT DISTINCT substring(canonical_name FROM '[^.]*$') :: text FROM library_items
  |])

-- | The indexed libraries, and the number of modules that could not be indexed.
coverage :: Connection -> IO ([T.Text], Int64)
coverage conn = orThrow $ flip run conn $ transactionNoRetry RepeatableRead Read do
  libraries <- Tx.statement () [vectorStatement|
    SELECT DISTINCT split_part(canonical_name, ';', 1) :: text FROM library_items ORDER BY 1
    |]
  recorded <- Tx.statement () [singletonStatement|
    SELECT (to_regclass('module_problems') IS NOT NULL) :: boolean
    |]
  missing <- if not recorded then pure 0 else Tx.statement () [singletonStatement|
    SELECT count(DISTINCT source_module) :: int8 FROM module_problems
    |]
  pure (V.toList libraries, missing)

-- | The bodies of the definitions that searches may unfold, decoded on demand.
-- Large bodies are proofs or computed data rather than abbreviations.
smallDefinitions :: Connection -> IO (M.Map QName Term)
smallDefinitions conn = orThrow $ flip run conn $ statement () $ dynamicallyParameterized sql rows False
  where
    sql = "SELECT canonical_name, body FROM library_items WHERE body IS NOT NULL AND octet_length(body) <= 2000"
    rows = fmap Lazy.fromList $ Decoders.rowList do
      name <- Decoders.column nonNullQNameDec
      ~body <- decode <$> Decoders.column (Decoders.nonNullable Decoders.bytea)
      pure (name, body)
    decode = either (impossible "smallDefinitions") id . unflat

maxStatementBytes :: Int
maxStatementBytes = 32000

parS :: Snippet.Snippet -> Snippet.Snippet
parS s = "(" <> s <> ")"

orS :: NE.NonEmpty Snippet.Snippet -> Snippet.Snippet
orS ss = fmap parS ss `sepBy` " OR "

andS :: NE.NonEmpty Snippet.Snippet -> Snippet.Snippet
andS ss = fmap parS ss `sepBy` " AND "

listS :: NE.NonEmpty Snippet.Snippet -> Snippet.Snippet
listS ss = parS $ ss `sepBy` ", "

infix 3 `sepBy`

sepBy :: (Semigroup m) => NE.NonEmpty m -> m -> m
sepBy xs sep = sconcat (NE.intersperse sep xs)

--------------------------------------------------------------------------------
-- Utils

data QName' = QName'
  { moduleName :: ModuleName,
    name :: Name
  }
  deriving stock (Eq, Ord, Show, Generic)
  deriving anyclass (Hashable, Flat, NFData)

ignoreLibName :: QName -> QName'
ignoreLibName QName {..} = QName' {..}

pqNameToEither :: PQName -> Either QName' Name
pqNameToEither = \case
  Qual m x -> Left (QName' m x)
  Unqual x -> Right x

unzip14 ::
  V.Vector (a, b, c, d, e, f, g, h, i, j, k, l, m, n) ->
  ( V.Vector a,
    V.Vector b,
    V.Vector c,
    V.Vector d,
    V.Vector e,
    V.Vector f,
    V.Vector g,
    V.Vector h,
    V.Vector i,
    V.Vector j,
    V.Vector k,
    V.Vector l,
    V.Vector m,
    V.Vector n
  )
unzip14 xs =
  ( V.map (\(a, _, _, _, _, _, _, _, _, _, _, _, _, _) -> a) xs,
    V.map (\(_, b, _, _, _, _, _, _, _, _, _, _, _, _) -> b) xs,
    V.map (\(_, _, c, _, _, _, _, _, _, _, _, _, _, _) -> c) xs,
    V.map (\(_, _, _, d, _, _, _, _, _, _, _, _, _, _) -> d) xs,
    V.map (\(_, _, _, _, e, _, _, _, _, _, _, _, _, _) -> e) xs,
    V.map (\(_, _, _, _, _, f, _, _, _, _, _, _, _, _) -> f) xs,
    V.map (\(_, _, _, _, _, _, g, _, _, _, _, _, _, _) -> g) xs,
    V.map (\(_, _, _, _, _, _, _, h, _, _, _, _, _, _) -> h) xs,
    V.map (\(_, _, _, _, _, _, _, _, i, _, _, _, _, _) -> i) xs,
    V.map (\(_, _, _, _, _, _, _, _, _, j, _, _, _, _) -> j) xs,
    V.map (\(_, _, _, _, _, _, _, _, _, _, k, _, _, _) -> k) xs,
    V.map (\(_, _, _, _, _, _, _, _, _, _, _, l, _, _) -> l) xs,
    V.map (\(_, _, _, _, _, _, _, _, _, _, _, _, m, _) -> m) xs,
    V.map (\(_, _, _, _, _, _, _, _, _, _, _, _, _, n) -> n) xs
  )
{-# INLINE unzip14 #-}
