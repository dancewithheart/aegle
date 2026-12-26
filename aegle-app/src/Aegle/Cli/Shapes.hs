-- | Recognise statements that are laws of an operation, whatever the operation
-- is: a homomorphism, a unit, composition of maps, an exchange of two sums.
--
-- The operations of a law are found by comparing its sides, so no list of
-- known operations is needed. Only the outer form of the statement is read;
-- side conditions are not reported. An operation with several laws of a fold
-- is probably a fold, and general theorems about folds may replace its lemmas.
module Aegle.Cli.Shapes
  ( Command (..),
    shapes,

    -- * Exported for tests
    Shape (..),
    recognise,
    foldLaws,

    -- * Terms, for "Aegle.Cli.Laws"
    normalise,
    isEquality,
    constant,
    headName,
    sameHead,
    spine,
    arguments,
    under,
    etaApp,
    etaLam,
    beta,
    rename,
  )
where

import Aegle.Cli.Names
import Aegle.Cli.Search hiding (Command (..))
import Aegle.Core.Name
import Aegle.Core.Term
import Aegle.Database.Backend
import Aegle.Database.Backend.PostgreSQL
import Aegle.Prelude hiding ((.=))
import Data.Aeson ((.=))
import Data.Aeson qualified as JSON
import Data.ByteString.Lazy.Char8 qualified as BL
import Data.List (zip4)
import Data.List.NonEmpty qualified as NE
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Text.IO qualified as T
import Hasql.Connection.Setting (Setting)
import System.Exit
import System.IO

data Command = Command
  { connSetting :: Setting,
    -- | All modules if absent.
    target :: Maybe T.Text,
    law :: Maybe T.Text,
    output :: Output
  }

data Shape = Shape
  { law :: T.Text,
    -- | The operation that has the law, if it is a constant.
    operation :: Maybe QName,
    -- | The other operations of the law.
    with :: [QName]
  }
  deriving stock (Eq, Ord, Show)

-- | Laws that every fold over an index has; the summands are functions.
foldLaws :: [T.Text]
foldLaws = ["pointwise congruence", "pointwise homomorphism", "pointwise unit", "scaling", "exchange", "splitting"]

--------------------------------------------------------------------------------
-- Recognition

recognise :: Type -> [Shape]
recognise statement = case spine conclusion of
  (relation, args)
    | (r : l : _) <- reverse args ->
        S.toList . S.fromList . filter (isJust . (.operation)) $
          let (under', (l', r')) = applied 0 (l, r)
              ps = S.map (+ Index under') parameters
           in congruence relation l r <> if l == r || not (isEquality relation) then [] else equation under' ps l' r' <> equation under' ps r' l'
  _ -> []
  where
    TeleView binders conclusion = teleView (normalise statement)
    -- the types of the arguments, in the scope of the conclusion
    hypotheses = [weakenBy (k + 1) a | (k, (_, a)) <- zip [0 ..] binders]
    -- variables that other arguments depend on, such as a ring or its carrier
    parameters = foldMap freeVars [a | a <- hypotheses, isNothing (sides a)]

    premises = mapMaybe sides hypotheses

    congruence relation l r
      | l /= r, covered 0 l r, (l, r) `notElem` map snd premises =
          [shape (if any fst used then "pointwise congruence" else "congruence") (Just l) [relation]]
      | otherwise = []
      where
        used = [(pointwise, p) | (pointwise, (a, b)) <- premises, a /= b, p <- [(a, b), (b, a)]]
        covered d a b =
          a == b
            || (a, b) `elem` [(weakenBy d x, weakenBy d y) | (_, (x, y)) <- used]
            || case (a, b) of
              (App t u, App t' u') -> covered d t t' && covered d u u'
              (Lam _ t, Lam _ t') -> covered (d + 1) t t'
              (Pair t u, Pair t' u') -> covered d t t' && covered d u u'
              (Proj1 t, Proj1 t') -> covered d t t'
              (Proj2 t, Proj2 t') -> covered d t t'
              _ -> False

    -- The two sides of a premise ∀ i → R (a i) (b i), as functions of i, and
    -- whether there is an i.
    sides = \case
      Pi _ _ b -> do
        (pointwise, (x, y)) <- sides b
        if any (S.member 0 . freeVars) [x, y]
          then Just (True, (etaLam x, etaLam y))
          else Just (pointwise, (strengthen x, strengthen y))
      t | (_, args@(_ : _ : _)) <- spine t, (y : x : _) <- reverse args -> Just (False, (x, y))
      _ -> Nothing

    equation added ps l r =
      concat
        [ -- h (x ∙ y) = h x ∘ h y
          [ shape ((if pointwise then "pointwise " else "") <> name) (Just h) [op, op']
            | App (App op' r1) r2 <- [r],
              (Just h, [m, a, b]) <- positions [l, r1, r2],
              Just (pointwise, exchanged, op) <- [combines m a b],
              let name = if exchanged then "antihomomorphism" else "homomorphism"
          ],
          -- S (m + n) f = S m f ∙ S n f′; if the last argument is the combined
          -- one, the others are implicit and the law is a homomorphism
          [ shape (if common i then "homomorphism" else "splitting") (Just h) [op, op']
            | App (App op' r1) r2 <- [r],
              Just (h, ls, as, bs) <- [three l r1 r2],
              (i, Just (False, False, op)) <- zip [0 :: Int ..] (zipWith3 combines ls as bs),
              let common n = drop (n + 1) ls == drop (n + 1) as && drop (n + 1) as == drop (n + 1) bs,
              common i || all (partOf (last' ls) . last') [as, bs] && last' as /= last' bs
          ],
          -- the same with implicit m and n: S f = S (λ i → f (p i)) ∙ S (λ i → f (q i))
          [ shape "splitting" (Just h) [op']
            | App (App op' r1) r2 <- [r],
              Just (h, ls@(_ : _), as, bs) <- [three l r1 r2],
              last' as /= last' bs && all ((/= last' ls) . last') [as, bs] && all (partOf (last' ls) . last') [as, bs]
          ],
          -- S (λ i → x · f i) = x · S f
          [ shape "scaling" (Just (g U)) [k]
            | (summand, g) <- arguments l,
              App k _ <- [r],
              let r' = weakenBy 1 r,
              (sum', context) <- subterms r',
              sum' /= r',
              (f, g') <- arguments sum',
              g' U == weakenBy 1 (g U),
              0 `S.notMember` freeVars f,
              under summand == context (etaApp f)
          ],
          -- h ε = ε
          [ shape "unit" (Just g) [e, r]
            | constant ps r,
              App g e <- [l],
              all (\t -> fromParameters ps t || isVar t) (snd (spine g)),
              constant ps e
          ],
          -- S (λ _ → ε) = ε, also from the premise ∀ i → f i = ε
          [ shape "pointwise unit" (Just (g U)) [strengthen e, r]
            | constant ps r,
              (summand, g) <- arguments l,
              all (\t -> t == U || fromParameters ps t || isVar t) (snd (spine (g U))),
              Lam _ e <- summand : [weakenBy added b | (True, (a, b)) <- premises, weakenBy added a == summand],
              0 `S.notMember` freeVars e,
              constant ps (strengthen e)
          ],
          -- S (λ i → T (λ j → f i j)) = T (λ j → S (λ i → f i j))
          [ shape "exchange" (Just (s U)) [t' U]
            | (outer, s) <- arguments l,
              (inner, t) <- arguments (under outer),
              (outer', t') <- arguments r,
              t U == weakenBy 1 (t' U),
              (inner', s') <- arguments (under outer'),
              s' U == weakenBy 1 (s U),
              under inner == exchangeVars (under inner'),
              S.fromList [0, 1] `S.isSubsetOf` freeVars (under inner)
          ],
          -- M g (M f x) = M (g ∘ f) x; the same with another product of f and g is an action
          [ if sameHead op m then shape "associativity" (Just m) [] else shape "action" (Just m) [op]
            | App (App m g) (App (App m' f) x) <- [l],
              App (App m'' k) x' <- [r],
              x == x' && sameHead m m' && sameHead m m'',
              Just (False, _, op) <- [combines k g f]
          ],
          -- M g (M f x) = M (f then g) x. The transformations f and g may have
          -- several components, and x may be any argument of M. The law is
          -- the same for every kind of map; "then" says which kind it is.
          [ shape name (Just m) []
            | (m, gs) <- [spine l],
              (m', cs) <- [spine r],
              m == m' && isOpaque m && length gs == length cs,
              (i, inner) <- zip [0 ..] gs,
              (m'', fs) <- [spine inner],
              m == m'' && length fs == length gs && fs !! i == cs !! i,
              Just parts <- [traverse (component added m i gs) [z | z@(j, _, _, _) <- zip4 [0 ..] gs fs cs, j /= i]],
              Just name <- [mapName (catMaybes parts)]
          ],
          -- h (M f x) = M' f (h x) for different M and M'
          [ shape "naturality" (Just h) [k, k']
            | App h inner <- [l],
              (k, as@(_ : _ : _)) <- [spine inner],
              (k', bs@(_ : _ : _)) <- [spine r],
              isOpaque k && isOpaque k' && k /= k',
              App h' x <- [last' bs],
              x == last' as && sameHead h h',
              let f = last' (init as),
              f == last' (init bs) && isFunction added f
          ],
          -- bind (pure a) f = f a
          [ shape "bind left identity" (Just m) [e]
            | App f a <- [r],
              isVar f,
              (m, args) <- [spine l],
              isOpaque m && f `elem` args,
              App e a' <- args,
              a == a' && isJust (headName e)
          ],
          -- join (map join x) = join (join x) and join (map pure x) = x
          [ shape "join associativity" (Just j) [m]
            | App j (App (App m j') x) <- [l],
              App j1 (App j2 x') <- [r],
              x == x' && all (sameHead j) [j', j1, j2],
              all (all (\t -> t == U || fromParameters ps t || isVar t && closed ps t) . snd . spine) [j, j', j1, j2]
          ],
          -- the laws of a lens; get and put may take further arguments
          [ shape "lens get-put" (Just g) [p]
            | (g, args) <- [spine l],
              isOpaque g,
              inner <- args,
              (p, vs) <- [spine inner],
              isOpaque p && g /= p && isVar r && r `elem` vs && not (closed ps r),
              any (\v -> v /= r && isVar v && not (closed ps v)) vs,
              length args > 1 || last' vs /= r
          ],
          [ shape "lens put-get" (Just p) [g]
            | isVar r && not (closed ps r),
              (p, args) <- [spine l],
              isOpaque p && r `elem` args,
              inner <- args,
              (g, vs) <- [spine inner],
              isOpaque g && g /= p && r `elem` vs
          ],
          [ shape "lens put-put" (Just p) []
            | (p, as) <- [spine l],
              (p', cs) <- [spine r],
              isOpaque p && p == p' && length as == length cs,
              (i, inner) <- zip [0 ..] as,
              (p'', bs) <- [spine inner],
              p == p'' && length bs == length as && bs !! i == cs !! i,
              let others xs = [x | (j, x) <- zip [0 :: Int ..] xs, j /= i],
              others as == others cs && others as /= others bs
          ],
          [shape "map identity" (Just m) [] | App (App m (Lam _ (Var 0))) x <- [l], x == r],
          [ shape "identity element" (Just op) [e]
            | App (App op a) b <- [l],
              (e, x) <- [(a, b), (b, a)],
              x == r && constant ps e && not (closed ps x)
          ],
          [shape "inverse" (Just h) [k] | App h t <- [l], App k x <- [t], x == r, not (sameHead h k), not (closed ps x)],
          -- h (k x) = k (h x), where x may be any argument of h
          [ shape "commutation" (Just h) [k]
            | App k inner <- [r],
              (x, context) <- subterms inner,
              x /= inner && not (null (freeVars x)),
              (App k' x', context') <- subterms l,
              x == x' && similar k k' && context U == context' U,
              (h, _) <- [spine inner],
              not (sameHead h k)
          ],
          [ shape "associativity" (Just op) []
            | App (App op (App (App op1 x) y)) z <- [l],
              App (App op2 x') (App (App op3 y') z') <- [r],
              all (== op) [op1, op2, op3] && [x, y, z] == [x', y', z']
          ],
          [shape "commutativity" (Just op) [] | App (App op x) y <- [l], App (App op' x') y' <- [r], op == op' && x == y' && y == x', x < y],
          [shape "idempotence" (Just op) [] | App (App op x) y <- [l], x == y && x == r && not (closed ps x)],
          [shape "idempotence" (Just h) [] | App h (App h' x) <- [l], App h'' x' <- [r], h == h' && h == h'' && x == x' && not (closed ps x)]
        ]

    -- How a component of the composite comes from the components g and f:
    -- unchanged (a type), or by composition in one of three ways.
    component added m i gs (j, g, f, c)
      | all (isFunction added) [f, g] && covariant = Just (Just '+')
      | all (isFunction added) [f, g] && contravariant = Just (Just '-')
      | all (isFunction added) [f, g] && kleisli = Just (Just 'K')
      | c == g || c == f = Just Nothing
      | otherwise = Nothing
      where
        covariant = under c == etaApp (weakenBy 1 g) `after` etaApp (weakenBy 1 f)
        contravariant = under c == etaApp (weakenBy 1 f) `after` etaApp (weakenBy 1 g)
        kleisli = case spine (under c) of
          (m', as) -> m' == m && length as == length gs && as !! j == weakenBy 1 g && as !! i == etaApp (weakenBy 1 f)

    mapName = \case
      "+" -> Just "map composition"
      "-" -> Just "contramap composition"
      "K" -> Just "bind associativity"
      "++" -> Just "bimap composition"
      "-+" -> Just "dimap composition"
      "" -> Nothing
      vs -> Just ("map composition (" <> T.intersperse ',' (T.pack vs) <> ")")

    isOpaque = \case Opaque _ -> True; _ -> False

    -- a function: a variable whose type is a function type, or λ
    isFunction added = \case
      Lam _ _ -> True
      Var (Index i) | i >= added, Pi {} : _ <- drop (i - added) hypotheses -> True
      _ -> False

    closed ps x = freeVars x `S.isSubsetOf` ps

    three l a b = case (spine l, spine a, spine b) of
      ((h, ls), (h1, as), (h2, bs)) | h == h1, h == h2, length ls == length as, length ls == length bs -> Just (h, ls, as, bs)
      _ -> Nothing
    last' = fromMaybe U . listToMaybe . reverse
    partOf f = \case
      a | a == f -> True
      Lam _ (App g t) -> g == weakenBy 1 f && t /= Var 0 && 0 `S.member` freeVars t
      _ -> False

    shape law operation others = Shape {operation = operation >>= headName, with = mapMaybe headName others, ..}

isEquality :: Term -> Bool
isEquality relation = case spine relation of
  (Opaque (QName _ _ (Name x)), _) -> any (`T.isInfixOf` x) ["≡", "≈", "≋", "≗", "≐", "≃", "≅", "∼", "≑", "＝", "Id", "htpy", "eq"]
  (Var _, _) -> True
  _ -> False

-- | Is the term a constant, such as 0# of a ring, given the variables that are
-- parameters? A term computed from closed terms, such as + 3, is not one:
-- f 2 = 3 is a computation, not a law.
constant :: S.Set Index -> Term -> Bool
constant ps c = case spine c of
  (Opaque _, args) -> all (fromParameters ps) args
  _ -> False

fromParameters :: S.Set Index -> Term -> Bool
fromParameters ps t = case spine t of
  (Var i, _) -> i `S.member` ps
  (Opaque _, args@(_ : _)) -> all (fromParameters ps) args
  _ -> False

isVar :: Term -> Bool
isVar t = case spine t of
  (Var _, _) -> True
  _ -> False

headName :: Term -> Maybe QName
headName t = case spine t of
  (Opaque x, _) -> Just x
  (Lam _ b, []) -> headName b
  _ -> Nothing

-- | Equal up to implicit arguments, which come first.
similar :: Term -> Term -> Bool
similar s t = s == t || sameHead s t && fmap NE.last (NE.nonEmpty (snd (spine s))) == fmap NE.last (NE.nonEmpty (snd (spine t)))

sameHead :: Term -> Term -> Bool
sameHead s t = isJust (headName s) && headName s == headName t

spine :: Term -> (Term, [Term])
spine t = let AppView h args = appView t in (h, args)

-- | m = a ∙ b, also for functions: m i = a i ∙ b i. The results say whether
-- they are functions, and whether a and b are exchanged.
combines :: Term -> Term -> Term -> Maybe (Bool, Bool, Term)
combines m a b = case m of
  App (App op x) y
    | (x, y) == (a, b) -> Just (False, False, op)
    | (x, y) == (b, a) -> Just (False, True, op)
  Lam _ t -> (\(_, exchanged, op) -> (True, exchanged, op)) <$> combines t (etaApp (weakenBy 1 a)) (etaApp (weakenBy 1 b))
  _ -> Nothing

-- | The places where the terms may differ while everything around is equal,
-- with the outermost operation around the place.
positions :: [Term] -> [(Maybe Term, [Term])]
positions = go Nothing
  where
    go around ts = (around, ts) : inside around ts
    inside around ts
      | same ts = []
      | Just (fs, xs) <- unzip <$> traverse app ts =
          if same fs then go (around <|> listToMaybe fs) xs else if same xs then go (around <|> listToMaybe fs) fs else []
      | Just bs <- traverse lam ts = go around bs
      | otherwise = []
    same xs = and (zipWith (==) xs (drop 1 xs))
    app = \case App f x -> Just (f, x); _ -> Nothing
    lam = \case Lam _ t -> Just t; _ -> Nothing

-- | The subterms outside binders, each with the term around it.
subterms :: Term -> [(Term, Term -> Term)]
subterms t =
  (t, id) : case t of
    App f x -> [(s, \u -> App (c u) x) | (s, c) <- subterms f] <> [(s, App f . c) | (s, c) <- subterms x]
    _ -> []

-- | The arguments of the outermost operation, each with the term around it.
arguments :: Term -> [(Term, Term -> Term)]
arguments = \case
  App f x -> (x, App f) : [(y, \u -> App (c u) x) | (y, c) <- arguments f]
  _ -> []

-- | The body of a function, for the variable 0.
under :: Term -> Term
under = \case
  Lam _ t -> t
  f -> App (weakenBy 1 f) (Var 0)

-- | Apply a term, which is already in the scope of the variable 0, to it.
etaApp :: Term -> Term
etaApp = \case
  Lam _ t -> rename (\d i -> if i > d then i - 1 else i) t
  f -> App f (Var 0)

etaLam :: Term -> Term
etaLam = \case
  App f (Var 0) | 0 `S.notMember` freeVars f -> strengthen f
  t -> Lam "_" t

-- | Application, with one step of reduction.
beta :: Term -> Term -> Term
beta f v = case f of
  Lam _ b -> strengthen (b `after` weakenBy 1 v)
  _ -> App f v

-- | g x after replacing x, the variable 0, by the given term.
after :: Term -> Term -> Term
after g u = go 0 g
  where
    go d = \case
      Var i | i == Index d -> weakenBy d u
      t@(Var _; Opaque _; U) -> t
      Pi x a b -> Pi x (go d a) (go (d + 1) b)
      Lam x t -> Lam x (go (d + 1) t)
      App t v -> App (go d t) (go d v)
      Sigma x a b -> Sigma x (go d a) (go (d + 1) b)
      Pair t v -> Pair (go d t) (go d v)
      Proj1 t -> Proj1 (go d t)
      Proj2 t -> Proj2 (go d t)

-- | An equation of functions at an argument, and an equation at an argument
-- that nothing else mentions as an equation of functions.
-- The result counts the added variables.
applied :: Int -> (Term, Term) -> (Int, (Term, Term))
applied !n = \case
  (a, b)
    | any isLam [a, b] -> applied (n + 1) (etaApp (weakenBy 1 a), etaApp (weakenBy 1 b))
  (App a (Var i), App b (Var j)) | i == j, i `S.notMember` freeVars a, i `S.notMember` freeVars b, isApp a || isApp b -> applied n (a, b)
  ab -> (n, ab)
  where
    isApp = \case App _ _ -> True; _ -> False
    isLam = \case Lam _ _ -> True; _ -> False

-- | Remove the unused variable 0 from the scope.
strengthen :: Term -> Term
strengthen = weakenBy (-1)

exchangeVars :: Term -> Term
exchangeVars = rename \d i -> if i == d then d + 1 else if i == d + 1 then d else i

rename :: (Index -> Index -> Index) -> Term -> Term
rename f = go 0
  where
    go d = \case
      Var i -> Var (f d i)
      t@(Opaque _; U) -> t
      Pi x a b -> Pi x (go d a) (go (d + 1) b)
      Lam x t -> Lam x (go (d + 1) t)
      App t u -> App (go d t) (go d u)
      Sigma x a b -> Sigma x (go d a) (go (d + 1) b)
      Pair t u -> Pair (go d t) (go d u)
      Proj1 t -> Proj1 (go d t)
      Proj2 t -> Proj2 (go d t)

-- | Without names of variables and with functions in their shortest form.
normalise :: Term -> Term
normalise = \case
  t@(Var _; Opaque _; U) -> t
  Pi _ a b -> Pi "_" (normalise a) (normalise b)
  Lam _ t -> etaLam (normalise t)
  App t u -> case App (normalise t) (normalise u) of
    v | (Opaque (QName _ "Function.Base" (Name x)), args) <- spine v -> case args of
      -- composition has three implicit types, and its first function has an implicit argument
      _ : _ : _ : g : f : rest | x `elem` ["_∘_", "_∘′_"] ->
        let g' = if x == "_∘_" then etaApp (weakenBy 1 g) else weakenBy 1 g
         in foldl' beta (etaLam (beta g' (etaApp (weakenBy 1 f)))) rest
      _ : rest | x == "id" -> foldl' beta (Lam "_" (Var 0)) rest
      _ -> v
    App f v -> beta f v
    v -> v
  Sigma _ a b -> Sigma "_" (normalise a) (normalise b)
  Pair t u -> Pair (normalise t) (normalise u)
  Proj1 t -> Proj1 (normalise t)
  Proj2 t -> Proj2 (normalise t)

--------------------------------------------------------------------------------
-- Command

data Row = Row
  { library :: T.Text,
    source :: T.Text,
    name :: T.Text,
    shape :: Shape
  }

shapes :: Command -> IO ()
shapes Command {law = wanted, ..} = do
  n <- displayLimit output {limit = output.limit <|> (if isJust target then Nothing else Just 30)}
  let read' :: Maybe T.Text -> (a -> LibraryItem -> a) -> a -> IO a
      read' inModule step start = withConnect connSetting \conn -> foldStatements conn output.library inModule [] (NE.singleton []) (\acc -> pure . foldl' step acc . filter usable) start
  (rows, count) <- read' target add ([], 0 :: Int)
  for_ target \m -> when (count == 0) do
    modules <- read' Nothing (\found item -> S.insert (coerce item.moduleName) found) S.empty
    die . T.unpack $ "No indexed module " <> m <> " with a function. Similar: " <> T.intercalate ", " (take 5 (namesLike m (S.toList modules)))
  let ordered = reverse rows
  if isJust target || isJust wanted
    then do
      let (shown, rest) = splitAt n ordered
      if output.json
        then json [JSON.object (["library" .= r.library, "module" .= r.source, "name" .= r.name] <> fields r.shape) | r <- shown] rest
        else do
          for_ shown \r -> T.putStrLn $ (if isJust target then "" else r.source <> ".") <> r.name <> " : " <> describe r.shape
          when (isJust target) $ for_ (folds 2 ordered) \(op, found) -> T.putStrLn $ "\n" <> foldLine op found
          footer shown rest "laws"
    else do
      let (shown, rest) = splitAt n (filter (own . fst) (folds 3 ordered))
      if output.json
        then json [JSON.object ["operation" .= qualified op, "laws" .= M.map (map place) found, "missing" .= missing found] | (op, found) <- shown] rest
        else do
          for_ shown \(op, found) -> do
            T.putStrLn $ foldLine op found
            for_ (M.toList found) \(l, rs) -> T.putStrLn $ "    " <> l <> ": " <> T.intercalate ", " (take 4 (nubOrd (map place rs))) <> (if length rs > 4 then ", …" else "")
          footer shown rest "operations with laws of a fold"
  where
    usable item = item.kind == DKFunction && isNothing item.copyOf
    add (rows, !count) item = length found `seq` (found <> rows, count + 1)
      where
        source = coerce item.moduleName
        QName (LibName library) _ (Name name) = item.canonicalName
        found = [forced Row {..} | shape <- recognise item.originalSignature, maybe True (`elem` ["all", shape.law]) wanted]
        forced r = T.length r.shape.law `seq` maybe () (`seq` ()) r.shape.operation `seq` length r.shape.with `seq` r
    -- operations with several different laws of a fold, those with most first
    folds least rows =
      sortOn (\(op, found) -> (Down (M.size found), op)) . filter ((>= least) . M.size . snd) . M.toList $
        M.fromListWith (M.unionWith (flip (<>))) [(op, M.singleton r.shape.law [r]) | r <- rows, r.shape.law `elem` foldLaws, Just op <- [r.shape.operation]]
    missing found = filter (`M.notMember` found) foldLaws
    own (QName (LibName l) _ _) = isJust output.library || l `notElem` ["standard-library-2.4", "agda-unimath", "agda-categories"]
    place r = r.source <> "." <> r.name
    describe s = s.law <> foldMap ((" of " <>) . short) s.operation <> (if null s.with then "" else " (" <> T.intercalate ", " (map short (nubOrd s.with)) <> ")")
    short (QName _ _ (Name x)) = x
    foldLine op found = qualified op <> " has " <> T.pack (show (M.size found)) <> " of " <> T.pack (show (length foldLaws)) <> " laws of a fold" <> (if null (missing found) then "" else "; not found: " <> T.intercalate ", " (missing found))
    fields s = ["law" .= s.law, "operation" .= fmap qualified s.operation, "with" .= map qualified s.with]
    json results rest = BL.putStrLn . JSON.encode $ JSON.object ["results" .= results, "truncated" .= not (null rest)]
    footer shown rest what = hPutStrLn stderr $ show (length shown) <> " of " <> show (length shown + length rest) <> " " <> what
