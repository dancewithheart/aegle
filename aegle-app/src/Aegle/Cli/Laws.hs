-- | Find instances of the laws that a library of shapes states.
--
-- A shape is a record whose parameters are operations and whose fields are
-- laws. A law of the shape is a field, or a lemma with such a record as a
-- hypothesis. Its statement is the pattern: the parameters of the records must
-- become constants, and the variables after them may become any terms. A new
-- law therefore needs only a new lemma in the library. A relation whose name
-- contains ≈ stands for equalities, and one with ≤ or ⊑ for other relations.
--
-- Elimination rules are recognised by their form, because their conclusion is a
-- predicate and not a relation.
module Aegle.Cli.Laws
  ( Command (..),
    laws,

    -- * Exported for tests
    Law (..),
    lawOf,
    instances,
    statementOf,
    Elimination (..),
    elimination,
  )
where

import Aegle.Cli.Search (qualified, withConnect)
import Aegle.Cli.Term
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.List.NonEmpty qualified as NE
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Hasql.Connection.Setting (Setting)
import System.Exit

data Command = Command
  { connSetting :: Setting,
    patterns :: T.Text,
    -- | Only the laws of shapes with this text in their names.
    shape :: Maybe T.Text,
    -- | (k, n): every n-th law from the k-th, so that n processes can share the work.
    part :: (Int, Int),
    -- | Where to look; everywhere if empty.
    libraries :: [T.Text]
  }

data Law = Law
  { -- | The records assumed: the name of each, and its arguments that are operations.
    shapesOf :: [(QName, [(Int, Int)])],
    -- | The operations, as variables of the conclusion; the value says whether it is a relation.
    operations :: M.Map Int Bool,
    names :: M.Map Int T.Text,
    conclusion :: Term,
    -- | Premises that an instance must have.
    premises :: [Term],
    -- | Variables for functions between types that the law quantifies over, as
    -- g in map g. They stand only for functions.
    arrows :: [Int],
    -- | Variables for elements. They do not stand for a parameter of the
    -- instance, such as its ring.
    points :: [Int],
    -- | Does the law only say that an operation respects the relation?
    isCongruence :: Bool,
    -- | How often the conclusion mentions its most frequent operation.
    occurrences :: Int
  }

-- | The law that a statement of the library expresses. There is none if the
-- conclusion is not a relation of two terms that mentions an operation.
lawOf :: T.Text -> Type -> Maybe Law
lawOf library statement = do
  let TeleView binders conclusion = teleView (withoutTypes [] (normalise statement))
      TeleView named _ = teleView statement
      types = [(k, weakenBy (k + 1) a) | (k, (_, a)) <- zip [0 ..] binders]
      records = [(k, r, args) | (k, a) <- types, (Opaque r@(QName (LibName l) _ _), args) <- [spine a], l == library]
  lastRecord <- listToMaybe [k | (k, _, _) <- records]
  let isOperation k = k > lastRecord && k `S.member` used && not (isSort k)
      isSort k = maybe False isUniverse (lookup k types)
      used = S.fromList [i | (_, _, args) <- records, Var (Index i) <- args]
      operations = M.fromList [(k, endsInSort a) | (k, a) <- types, isOperation k]
      shapesOf = [(r, [(j, i) | (j, Var (Index i)) <- zip [0 ..] args, i `M.member` operations]) | (_, r, args) <- reverse records]
      elements t = S.filter (< Index lastRecord) (freeVars t)
      operationsOf t = [i | Index i <- S.toList (freeVars t), M.lookup i operations == Just False]
  (left, right) <- relation operations conclusion
  let needsPremises = elements left /= elements right
      premises = [a | needsPremises, (k, a) <- types, k < lastRecord, isPremise operations a]
      quantified = \case Var (Index i) -> i < lastRecord && lookup i types == Just U; _ -> False
      arrows = [k | (k, Pi _ a _) <- types, k < lastRecord, quantified a]
      points = [k | (k, a) <- types, k < lastRecord, a /= U, k `notElem` arrows]
      isCongruence = needsPremises && fst (spine left) == fst (spine right)
      occurrences = most [i | (Var (Index i)) <- atoms conclusion, M.lookup i operations == Just False]
  guard $ any (not . null . operationsOf) (conclusion : premises)
  pure Law {names = M.fromList [(k, x) | (k, (Name x, _)) <- zip [0 ..] named], ..}
  where
    isUniverse = \case U -> True; Opaque _ -> True; App (Opaque _) _ -> True; _ -> False
    relation operations t = case spine t of
      (Var (Index i), [l, r]) | M.lookup i operations == Just True -> Just (l, r)
      _ -> Nothing
    -- ∀ i → a R b, without premises of its own
    isPremise operations = go (0 :: Int)
      where
        go d = \case
          Pi _ a b -> not (isRelation d a) && go (d + 1) b
          t -> isRelation d t
        isRelation d t = case spine t of
          (Var (Index i), [_, _]) -> M.lookup (i - d) operations == Just True
          _ -> False

-- | Leave out the arguments of variables that are types or indices: map {A} {B} g
-- becomes map g. An index is an argument on which the rest of the type depends,
-- as n in ∀ {n} → T n → T n; a function is not an index, because a proof about it
-- may follow. An instance may have any implicit arguments there, because a variable
-- for an operation stands for the operation with all its implicit arguments.
withoutTypes :: [Type] -> Term -> Term
withoutTypes = go
  where
    go context t = case t of
      Pi x a b -> Pi x (go context a) (go (a : context) b)
      Lam x b -> Lam x (go (Opaque (QName "" "" "") : context) b)
      Sigma x a b -> Sigma x (go context a) (go (a : context) b)
      Pair a b -> Pair (go context a) (go context b)
      Proj1 a -> Proj1 (go context a)
      Proj2 a -> Proj2 (go context a)
      App _ _
        | (Var i@(Index k), args) <- spine t,
          a : _ <- drop k context ->
            foldl' App (Var i) [go context x | (x, isType) <- zip args (typeArguments a <> repeat False), not isType]
        | (f, args) <- spine t -> foldl' App f (map (go context) args)
      _ -> t
    typeArguments = \case Pi _ a b -> (a == U || not (isPi a) && 0 `S.member` freeVars b) : typeArguments b; _ -> []
    isPi = \case Pi {} -> True; _ -> False

-- | A statement with its hypotheses, in the scope of the conclusion.
data Statement = Statement
  { target :: Term,
    hypotheses :: [Term],
    parameters :: S.Set Index,
    -- | Also the parameters in the types of the variables of the conclusion.
    objectParameters :: S.Set Index,
    -- | How often the conclusion mentions its most frequent constant.
    repetitions :: Int
  }

most :: Ord a => [a] -> Int
most xs = foldl' max 0 (M.fromListWith (+) [(x, 1) | x <- xs])

-- | The free variables and constants of a term, with repetitions.
atoms :: Term -> [Term]
atoms = go 0
  where
    go d = \case
      Var i -> [Var (i - d) | i >= d]
      t@(Opaque _) -> [t]
      U -> []
      Pi _ a b -> go d a <> go (d + 1) b
      Lam _ b -> go (d + 1) b
      App a b -> go d a <> go d b
      Sigma _ a b -> go d a <> go (d + 1) b
      Pair a b -> go d a <> go d b
      Proj1 a -> go d a
      Proj2 a -> go d a

statementOf :: Type -> Statement
statementOf t = Statement {..}
  where
    TeleView binders target = teleView (normalise t)
    hypotheses = [weakenBy (k + 1) a | (k, (_, a)) <- zip [0 ..] binders]
    repetitions = most [t' | t'@(Opaque _) <- atoms target]
    parameters = foldMap freeVars [a | a <- hypotheses, not (isRelation a)]
    -- a variable that the conclusion mentions is an object, as p : Poly R n, not a premise
    objectParameters = parameters <> foldMap freeVars [a | (k, a) <- zip [0 ..] hypotheses, k `S.member` freeVars target]
    isRelation = \case
      Pi _ _ b -> isRelation b
      a | (_, args) <- spine a -> length args >= 2

-- | The operations of the law in this statement, by variable.
instances :: Law -> Statement -> [M.Map Int QName]
instances law Statement {..} =
  take 8 . nubOrd $
    [ M.mapMaybeWithKey (\k t -> if k `M.member` law.operations then headName t else Nothing) env
      | repetitions >= law.occurrences, -- fails early for most laws
        t <- orientations target,
        env <- match law objectParameters 0 law.conclusion t M.empty >>= \env -> foldM premise env law.premises,
        all (maybe True isFunction . (`M.lookup` env)) law.arrows,
        all (maybe True (not . isParameter) . (`M.lookup` env)) law.points
    ]
  where
    isParameter = \case Var i -> i `S.member` parameters; _ -> False
    isFunction t = case spine t of
      (Lam _ _, []) -> True
      (Var (Index i), args) | a : _ <- drop i hypotheses -> arity a > length args
      _ -> False
    arity = \case Pi _ _ b -> 1 + arity b; _ -> 0 :: Int
    premise env p = [env' | h <- hypotheses, h' <- orientations h, env' <- match law objectParameters 0 p h' env]
    -- an equation may be written in the other direction
    orientations t = case t of
      App (App relation l) r | isEquality relation -> [t, App (App relation r) l]
      Pi x a b -> Pi x a <$> orientations b
      _ -> [t]

-- | An elimination rule: P x holds for all x if P holds for the elements that
-- the constructors build.
data Elimination = Elimination
  { constructors :: [QName],
    -- | Does a premise assume P for a part of the element that it builds?
    isInductive :: Bool
  }
  deriving stock (Eq, Show)

elimination :: Statement -> Maybe Elimination
elimination Statement {..} = do
  (Var predicate, args) <- Just (spine target)
  Var x <- listToMaybe (reverse args)
  -- P and x are arbitrary: P is a family of types, and nothing is assumed about x
  guard $ x /= predicate && maybe False endsInSort (typeOf predicate) && maybe False (not . endsInSort) (typeOf x)
  guard $ all ((x `S.notMember`) . freeVars) hypotheses
  let premises = [p | h <- reverse hypotheses, Just p <- [premise 0 False h]]
      premise d recursive = \case
        Pi _ a b -> premise (d + 1) (recursive || isJust (premise d False a)) b
        t | (Var i, as) <- spine t, i == predicate + d -> (recursive,) <$> listToMaybe (reverse as)
        _ -> Nothing
  names <- traverse (constructor . snd) premises
  guard $ not (null names)
  pure Elimination {constructors = names, isInductive = any fst premises}
  where
    typeOf (Index i) = listToMaybe (drop i hypotheses)
    constructor t = case spine t of (Opaque q, _) -> Just q; _ -> Nothing

type Env = M.Map Int Term

-- | match law parameters d p t: extend the values of the variables of the law
-- so that p becomes t. Both terms are below d common binders. The values are
-- in the scope outside them.
match :: Law -> S.Set Index -> Int -> Term -> Term -> Env -> [Env]
match law parameters = go
  where
    go d p t env = case p of
      Var (Index i)
        | i < d -> [env | p == t]
        | otherwise -> maybe [] (\v -> assign (i - d) v env) (outside d t)
      Lam _ b -> go (d + 1) b (under t) env
      Pi _ _ b -> case t of Pi _ _ c -> go (d + 1) b c env; _ -> []
      Opaque _ -> [env | p == t]
      App f a
        | (Var (Index i), as) <- spine p, i >= d, Just v <- M.lookup (i - d) env, not (isOperation (i - d)), Just as' <- traverse (value d env) as -> [env | foldl' beta (weakenBy d v) as' == t]
        | (Var (Index i), as) <- spine p, i >= d, (i - d) `M.notMember` env, not (isOperation (i - d)), Just ks <- traverse (local d) as, length (nubOrd ks) == length ks -> maybe [] (\v -> assign (i - d) v env) (abstract d ks t)
        | Var (Index i) <- f, i >= d -> [env'' | (s, context) <- zip (map fst (arguments t)) (contexts t), not (null (freeVars s)) || null (freeVars a), Just v <- [outside d context], env' <- assign (i - d) v env, env'' <- go d a s env']
        | App g b <- t -> (go d f g env >>= go d a b) <> flipped d f a t env
        | otherwise -> []
      _ -> [env | p == t]

    -- an operation of two arguments may take them in the other order
    flipped d f a t env = case (f, t) of
      (App (Var (Index i)) q, App (App h x) y)
        | i >= d && M.lookup (i - d) law.operations == Just False,
          Just h' <- outside d h ->
            assign (i - d) (Lam "_" (Lam "_" (App (App (weakenBy 2 h') (Var 0)) (Var 1)))) env >>= go d q y >>= go d a x
      _ -> []

    isOperation k = k `M.member` law.operations

    assign k v env = case (M.lookup k env, M.lookup k law.operations) of
      (Just v', Nothing) -> [env | v == v']
      (Just v', Just _) -> [env | v == v' || sameHead v v' && place v == place v']
      (Nothing, Nothing) -> [M.insert k v env]
      -- the relation of an abstract structure may be a variable
      (Nothing, Just True) -> [M.insert k v env | isJust (headName v) || isVariable v, suits (M.findWithDefault "" k law.names) v]
      (Nothing, Just False) -> [M.insert k v env | isJust (headName v), isFunction k || constant parameters v]
    -- where an operation takes its argument, if that is not the last one
    place = \case
      Lam _ (Lam _ b) -> (\(_, as) -> (length as, elemIndex (Var 1) as)) (spine b)
      Lam _ b -> (\(_, as) -> (length as, elemIndex (Var 0) as)) (spine b)
      _ -> (0, Nothing)
    isFunction k = k `S.member` functions
    functions = S.fromList [i | (i, False) <- M.toList law.operations, applied i]
    applied i = any (occursApplied i 0) (law.conclusion : law.premises)
    occursApplied i d = \case
      App f a -> f == Var (Index (i + d)) || occursApplied i d f || occursApplied i d a
      Lam _ b -> occursApplied i (d + 1) b
      Pi _ a b -> occursApplied i d a || occursApplied i (d + 1) b
      _ -> False
    -- the name of a relation in the library says whether it stands for an equality or an order
    suits name v
      | "≈" `T.isInfixOf` name = isEquality v
      | any (`T.isInfixOf` name) ["≤", "⊑"] = isVariable v || not (isEquality v)
      | otherwise = True
    isVariable v = case spine v of (Var _, _) -> True; _ -> False

    local d = \case Var (Index i) | i < d -> Just i; _ -> Nothing

    -- the term that a pattern stands for, if all its variables have values
    value d env = \case
      Var (Index i)
        | i < d -> Just (Var (Index i))
        | otherwise -> weakenBy d <$> M.lookup (i - d) env
      App f a -> beta <$> value d env f <*> value d env a
      Lam _ b -> etaLam <$> value (d + 1) env b
      t@(Opaque _) -> Just t
      _ -> Nothing

    -- the functions that give t when applied to one of its arguments
    contexts t = [etaLam (c (Var 0)) | (_, c) <- arguments (weakenBy 1 t)]

    outside d t
      | any (< Index d) (freeVars t) = Nothing
      | otherwise = Just (weakenBy (-d) t)

    -- λ ks → t, outside the d binders
    abstract d ks t
      | any (\i -> i < Index d && i `notElem` map Index ks) (freeVars t) = Nothing
      | otherwise = Just (foldr (const etaLam) (rename place t) ks)
      where
        n = length ks
        place depth i
          | i < depth = i
          | Just j <- lookup (coerce (i - depth)) (zip ks [0 ..]) = depth + Index (n - 1 - j)
          | otherwise = i - Index d + Index n

laws :: Command -> IO ()
laws Command {..} = withConnect connSetting \conn -> do
  let read' :: Maybe T.Text -> (a -> LibraryItem -> IO a) -> a -> IO a
      read' library step = foldStatements conn library Nothing [] (NE.singleton []) (\acc -> foldM step acc . filter usable)
  let share (k, n) xs = [x | (i, x) <- zip [0 ..] xs, i `mod` max 1 n == k]
  known <- share part <$> read' (Just patterns) (\acc item -> pure ([(item, law) | Just law <- [lawOf patterns item.originalSignature], maybe True (\x -> any ((x `T.isInfixOf`) . qualified . fst) law.shapesOf) shape] <> acc)) []
  when (null known && not eliminations) . die $ "No laws in the library " <> T.unpack patterns <> ". Add it: aegle add src/Shape/*.agda"
  for_ (reverse known) \(item, law) -> print' $ JSON.object ["law" .= qualified item.canonicalName, "congruence" .= law.isCongruence, "premises" .= not (null law.premises), "shapes" .= [JSON.object ["shape" .= r, "positions" .= [j | (j, i) <- args, i `elem` mentioned law]] | (r, args) <- shapeNames law]]
  when eliminations . for_ [False, True] $ \inductive ->
    print' $ JSON.object ["law" .= rule inductive, "congruence" .= False, "premises" .= False, "shapes" .= [JSON.object ["shape" .= eliminator inductive, "positions" .= [0 :: Int]]]]
  for_ (if null libraries then [Nothing] else map Just libraries) \library ->
    read' library (\() item -> unless (libraryOf item == patterns) (report known item)) ()
  where
    -- the rules are searched once, by the process with the first part
    eliminations = fst part == 0 && maybe True (\x -> any ((x `T.isInfixOf`) . eliminator) [False, True]) shape
    eliminator inductive = "Shape.Elimination." <> if inductive then "IsInductive" else "IsCover" :: T.Text
    rule inductive = eliminator inductive <> if inductive then ".ind" else ".elim"
    usable item = item.kind == DKFunction && isNothing item.copyOf
    libraryOf item = let QName (LibName l) _ _ = item.canonicalName in l
    -- the operations in the statement that are not relations
    mentioned law = [i | Index i <- foldMap (S.toList . freeVars) (law.conclusion : law.premises), M.lookup i law.operations == Just False]
    print' = BL.putStrLn . JSON.encode
    shapeNames law = [(qualified r, args) | (r, args) <- law.shapesOf]
    report known item =
      let statement = statementOf item.originalSignature
          QName _ _ (Name name) = item.canonicalName
       in do
          when eliminations . for_ (elimination statement) $ \Elimination {..} ->
            print' $
              JSON.object
                [ "law" .= rule isInductive,
                  "library" .= libraryOf item,
                  "module" .= (coerce item.moduleName :: T.Text),
                  "name" .= name,
                  "shapes" .= [JSON.object ["shape" .= eliminator isInductive, "operations" .= M.singleton ("0" :: T.Text) (T.intercalate " | " (sort (map qualified constructors)))]],
                  "operations" .= M.empty @T.Text @T.Text
                ]
          for_ known \(source, law) -> for_ (instances law statement) \env ->
            print' $
              JSON.object
                [ "law" .= qualified source.canonicalName,
                  "library" .= libraryOf item,
                  "module" .= (coerce item.moduleName :: T.Text),
                  "name" .= name,
                  -- for each record, the operations by the position of the parameter
                  "shapes" .= [JSON.object ["shape" .= r, "operations" .= M.fromList [(T.pack (show j), qualified q) | (j, i) <- args, Just q <- [M.lookup i env]]] | (r, args) <- shapeNames law],
                  "operations" .= M.fromList [(x, qualified q) | (i, q) <- M.toList env, Just x <- [M.lookup i law.names]]
                ]
