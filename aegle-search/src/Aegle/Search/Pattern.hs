{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE NoStrict #-}

-- | Search by pattern: find the declarations whose statement has the shape of
-- a type written in ordinary Agda syntax, with operators and without implicit
-- arguments.
--
-- This is first-order matching, not type isomorphism as in "Aegle.Search".
-- Implicit arguments are not marked in the index, so the matcher skips the
-- arguments that the pattern does not mention. It unfolds the definitions in a
-- statement where the pattern has something else, so @x ≤ y → y ≤ x → x ≡ y@
-- finds @Antisymmetric _≡_ _≤_@.
module Aegle.Search.Pattern
  ( Pattern (..),
    Constant (..),
    KnownName (..),
    Query (..),
    Part (..),
    Rank (..),
    Definitions,
    PatternError (..),
    queryWords,
    parsePatterns,
    requiredNames,
    unfoldQuery,
    commutedQueries,
    matchQuery,

    -- * For "Aegle.Search.Apply"
    View (..),
    views,
    unfold,
    var,
    covers,
    numeral,
    splitArgs,
    subterms,
    flipEquation,
    isDivision,
  )
where

import Aegle.Core.Evaluation
import Aegle.Core.Name
import Aegle.Core.Term (Term (..), freeVars, headTerm, termSize)
import Aegle.Prelude
import Data.Char
import Data.List qualified as L
import Data.Map.Strict qualified as M
import Data.Set qualified as S
import Data.Text qualified as T
import Prettyprinter hiding (parens)

--------------------------------------------------------------------------------
-- Patterns

-- | A constant as written in the pattern and the definitions it may denote.
data Constant = Constant
  { written :: T.Text,
    denotes :: S.Set QName,
    -- | The bodies of relations below the given number of λs, by the constant at
    -- the head.
    unfoldings :: M.Map QName [(Int, Term)]
  }
  deriving stock (Eq, Ord, Show)

-- | A constant that is recognised by its name only.
named :: T.Text -> Constant
named x = Constant x S.empty M.empty

data Pattern
  = PWild
  | PVar T.Text
  | PConst Constant
  | PNat Integer
  | PSet
  | PApp Pattern [Pattern]
  | PPi T.Text Pattern Pattern
  | PLam T.Text Pattern
  | -- | A word that is neither a variable nor the name of a definition.
    PUnknown T.Text
  deriving stock (Eq, Ord, Show)

-- | A name that is in scope somewhere in the index: its last component, the
-- modules that export it, and the definition it denotes.
data KnownName = KnownName
  { name :: T.Text,
    modulePath :: T.Text,
    canonical :: QName
  }
  deriving stock (Eq, Show)

data Query = Query
  { -- | Substrings of the declaration name.
    names :: [T.Text],
    -- | A declaration must match all of them.
    patterns :: [Part],
    -- | The empty type, for unfolding negations.
    bottom :: Constant
  }
  deriving stock (Show)

-- | A pattern with an arrow or a turnstile describes the whole statement. Any
-- other pattern may occur anywhere in it.
data Part = Whole Pattern | Anywhere Pattern
  deriving stock (Show)

data PatternError
  = SyntaxError
  | UnknownNames [T.Text]
  | NoConstant
  deriving stock (Eq, Show)

instance Exception PatternError where
  displayException = \case
    SyntaxError -> "Cannot parse the pattern. Write it as in Agda source, with spaces around operators, and add parentheses if in doubt."
    UnknownNames xs ->
      "No indexed definition is called " <> L.intercalate ", " (T.unpack <$> xs)
        <> ".\nVariables are single letters such as x or A, plurals such as xs, or names bound by a quantifier: ∀ {xs} → …"
    NoConstant -> "The pattern mentions no definition, so it would match almost everything. Use `search` for such types."

--------------------------------------------------------------------------------
-- Lexer

data Token = Special Char | Word T.Text
  deriving stock (Eq, Show)

tokenize :: T.Text -> [Token]
tokenize src = case T.uncons (T.stripStart src) of
  Nothing -> []
  Just (c, rest)
    | c `elem` specials -> Special c : tokenize rest
    | c == '\\' -> Word "λ" : tokenize rest
    | otherwise ->
        let (w, rest') = T.span (\x -> not (isSpace x) && x `notElem` specials) (T.stripStart src)
         in word w <> tokenize rest'
  where
    specials = "(){}⦃⦄;" :: String
    word w
      | w == "->" = [Word "→"]
      | w == "forall" = [Word "∀"]
      -- Agda requires a space before a comma. Accept its omission.
      | Just w' <- T.stripSuffix "," w, not (T.null w') = word w' <> [Word ","]
      | otherwise = [Word w]

keywords :: [T.Text]
keywords = ["→", "∀", "λ", ":", "_", ",", "⊢", "Set", "Prop", "Level"]

-- | The words of a query that may be names or parts of operators, and @⊥@,
-- which negations unfold to.
queryWords :: T.Text -> [T.Text]
queryWords src =
  "⊥" : nubOrd [part | Word w <- tokenize src, w `notElem` keywords, part <- lastPart w : operatorParts (lastPart w)]
  where
    lastPart = snd . splitQualifier
    operatorParts = filter (not . T.null) . T.splitOn "_"

-- | @Data.Nat._≤_@ is the name @_≤_@ with the qualifier @Data.Nat@.
splitQualifier :: T.Text -> ([T.Text], T.Text)
splitQualifier w = case T.splitOn "." w of
  parts | length parts > 1, not (any T.null parts) -> (L.init parts, L.last parts)
  _ -> ([], w)

--------------------------------------------------------------------------------
-- Operators

data Assoc = AssocLeft | AssocRight | AssocNone
  deriving stock (Eq)

-- | The index does not record fixities. These are the fixities of the
-- standard library; a variant such as @≤?@ or @+ℚ@ gets the fixity of its
-- first character. Other operators get Agda's default.
fixity :: T.Text -> (Assoc, Int)
fixity part =
  fromMaybe (AssocNone, 20) $ M.lookup part table <|> M.lookup (T.take 1 part) table
  where
    table =
      M.fromList $
        concat
          [ (,(AssocRight, 9)) <$> ["∘", "∘′"],
            (,(AssocRight, 8)) <$> ["^"],
            (,(AssocNone, 8)) <$> ["-", "⁻¹", "√", "!"],
            (,(AssocLeft, 7)) <$> ["*", "/", "·", "•", "⊗", "%", "⊓"],
            (,(AssocLeft, 6)) <$> ["+", "∸", "⊕", "⊔", "∩", "∪", "─"],
            (,(AssocRight, 6)) <$> ["∧"],
            (,(AssocRight, 5)) <$> ["∷", "++", "∨", "∺"],
            (,(AssocNone, 4)) <$> ["≡", "≢", "≈", "≉", "≤", "<", "≥", ">", "≰", "≮", "∈", "∉", "⊆", "⊂", "⊇", "∣", "∤", "≟", "≅", "∼", "~", "≃", "↔", "↭", "≗", "⊑"],
            (,(AssocRight, 4)) <$> [","],
            (,(AssocNone, 3)) <$> ["¬", "⇔", "⇒", "⟶"],
            (,(AssocRight, 2)) <$> ["×"],
            (,(AssocRight, 1)) <$> ["⊎"],
            (,(AssocRight, -1)) <$> ["$"]
          ]

data Piece = Hole | Part T.Text
  deriving stock (Eq, Show)

pieces :: T.Text -> [Piece]
pieces = L.intercalate [Hole] . map (\p -> [Part p | not (T.null p)]) . T.splitOn "_"

--------------------------------------------------------------------------------
-- Parser

data Scope = Scope
  { definitions :: Definitions,
    bound :: S.Set T.Text,
    known :: M.Map T.Text [KnownName],
    -- | Operators by their first name part.
    operators :: M.Map T.Text [(T.Text, [Piece])]
  }

type Parser = ReaderT Scope (StateT [Token] [])

-- | Prefer the first parser. Use the second one only if the first one fails.
orElse :: Parser a -> Parser a -> Parser a
orElse p q = ReaderT \scope -> StateT \s ->
  case runStateT (runReaderT p scope) s of
    [] -> runStateT (runReaderT q scope) s
    rs -> rs

next :: Parser Token
next = get >>= \case
  t : ts -> t <$ put ts
  [] -> empty

token :: Token -> Parser ()
token t = next >>= guard . (== t)

symbol :: T.Text -> Parser ()
symbol = token . Word

parens :: Char -> Char -> Parser a -> Parser a
parens open close p = token (Special open) *> p <* token (Special close)

binding :: [T.Text] -> Parser a -> Parser a
binding xs = local \s -> s {bound = foldr S.insert s.bound xs}

pBinder :: Parser T.Text
pBinder = next >>= \case
  Word x | x == "_" || x `notElem` keywords -> pure x
  _ -> empty

-- | @(x y : A)@, @{x y : A}@, @⦃ x : A ⦄@; after a quantifier also @x@ and @{x}@.
pBinderGroup :: Bool -> Parser [(T.Text, Pattern)]
pBinderGroup quantified =
  choice'
    [ parens '(' ')' typed,
      parens '{' '}' typed,
      parens '⦃' '⦄' typed,
      guard quantified *> parens '{' '}' untyped,
      guard quantified *> parens '⦃' '⦄' untyped,
      guard quantified *> (pure . (,PWild) <$> pBinder)
    ]
  where
    typed = do
      xs <- some' pBinder
      symbol ":"
      a <- pLevel `orElse` pType
      pure ((,a) <$> xs)
    untyped = map (,PWild) <$> some' pBinder
    -- Universe levels are erased in the index.
    pLevel = PWild <$ symbol "Level"

choice' :: [Parser a] -> Parser a
choice' = foldr orElse empty

some', many' :: Parser a -> Parser [a]
some' p = (:) <$> p <*> many' p
many' p = some' p <|> pure []

pType :: Parser Pattern
pType = pQuantified `orElse` pArrow
  where
    pQuantified = do
      quantified <- (True <$ symbol "∀") `orElse` pure False
      group <- pBinderGroup quantified
      binding (fst <$> group) do
        body <-
          choice'
            [ symbol "→" *> pType,
              guard quantified *> continue,
              pQuantified,
              symbol "×" *> (sigma group <$> pType)
            ]
        pure $ foldr (\(x, a) b -> PPi x a b) body (if isSigma body then [] else group)
    -- further binders of the same quantifier
    continue = do
      group <- pBinderGroup True
      binding (fst <$> group) do
        body <- (symbol "→" *> pType) `orElse` continue
        pure $ foldr (\(x, a) b -> PPi x a b) body group
    pArrow = do
      a <- pOperators (-10)
      (PPi "_" a <$> (symbol "→" *> pType)) `orElse` pure a
    sigma group body = PApp (PConst sigmaMark) [foldr (\(x, a) b -> PApp (PConst sigmaConstant) [a, PLam x b]) body group]
    isSigma = \case
      PApp (PConst c) [_] -> c == sigmaMark
      _ -> False

-- | Marks a pattern that was written @(x : A) × B@.
sigmaMark :: Constant
sigmaMark = named "(x : A) × B"

sigmaConstant :: Constant
sigmaConstant = named "Σ"

-- | An expression whose operators bind at least as tightly as the given level.
pOperators :: Int -> Parser Pattern
pOperators level = (pPrefix <|> pApplication) >>= continue
  where
    -- Try the longest expression first, but backtrack: in @∣ x ∣ + ∣ y ∣@ the
    -- second bar closes an absolute value although it could be divisibility.
    continue lhs = pInfix lhs <|> pure lhs
    pInfix lhs = do
      (qualifier, part) <- peekPart
      (op, rest) <- operatorsAt part \case
        Hole : Part p : rest | p == part -> Just rest
        _ -> Nothing
      let (assoc, prec) = fixity part
      guard $ prec >= level
      _ <- next
      args <- pRest (if assoc == AssocRight then prec else prec + 1) rest
      c <- constant qualifier op
      continue (apply (PConst c) (lhs : args))
    pPrefix = do
      (qualifier, part) <- peekPart
      (op, rest) <- operatorsAt part \case
        Part p : rest | p == part -> Just rest
        _ -> Nothing
      guard $ not (null rest) && L.last rest == Hole
      _ <- next
      args <- pRest (snd (fixity part)) rest
      c <- constant qualifier op
      pure $ apply (PConst c) args

-- | The remaining holes and name parts of an operator. A last hole takes an
-- expression of the given level. The inner holes take any expression without a
-- bare arrow, as in Agda: @p ∣ m → p ∣ n@ contains no absolute value.
pRest :: Int -> [Piece] -> Parser [Pattern]
pRest level = \case
  [] -> pure []
  [Hole] -> pure <$> (pLambda `orElse` pOperators level)
  Hole : rest -> (:) <$> pOperators (-10) <*> pRest level rest
  Part p : rest -> symbol p *> pRest level rest

peekPart :: Parser ([T.Text], T.Text)
peekPart = get >>= \case
  Word w : _ | w `notElem` (keywords L.\\ [","]) -> pure (splitQualifier w)
  _ -> empty

operatorsAt :: T.Text -> ([Piece] -> Maybe [Piece]) -> Parser (T.Text, [Piece])
operatorsAt part select = do
  ops <- asks (M.findWithDefault [] part . (.operators))
  lift $ lift [(op, rest) | (op, ps) <- ops, Just rest <- [select ps]]

pApplication :: Parser Pattern
pApplication = do
  f <- pAtom
  args <- pArguments
  final <- optional' pLambda
  pure $ case (f, args) of
    (PSet, _) -> PSet
    _ -> apply f (args <> maybeToList final)
  where
    optional' p = (Just <$> p) <|> pure Nothing
    -- A word such as @∣@ may continue an infix operator or open an argument.
    -- Prefer the operator: @p ∣ m ⊎ p ∣ n@ is a sum of divisibilities. The
    -- argument in @f ∣ x ∣ ≡ y@ is found by backtracking.
    pArguments = do
      infixNext <- (True <$ pInfixPart) `orElse` pure False
      let more = (:) <$> pAtom <*> pArguments
      if infixNext then pure [] <|> more else more <|> pure []
    pInfixPart = do
      (_, part) <- peekPart
      operatorsAt part \case
        Hole : Part p : rest | p == part -> Just rest
        _ -> Nothing

pLambda :: Parser Pattern
pLambda = do
  symbol "λ"
  xs <- some' pBinder
  -- The index prints @λ x. t@.
  let xs' = [fromMaybe x (T.stripSuffix "." x) | x <- xs]
      dotted = any ("." `T.isSuffixOf`) xs
  unless dotted $ symbol "→"
  body <- binding xs' pType
  pure $ foldr PLam body xs'

pAtom :: Parser Pattern
pAtom = choice' [pParens, pClosed, pWord]
  where
    pParens = parens '(' ')' (choice' [pLambda, pType, pName])
    -- a name that is also part of an operator
    pName = do
      Word w <- next
      let (qualifier, x) = splitQualifier w
      asks (M.member x . (.known)) >>= guard
      PConst <$> constant qualifier x
    pClosed = do
      (qualifier, part) <- peekPart
      (op, rest) <- operatorsAt part \case
        Part p : rest | p == part, not (null rest), L.last rest /= Hole -> Just rest
        _ -> Nothing
      _ <- next
      args <- pRest 0 rest
      c <- constant qualifier op
      pure $ apply (PConst c) args
    pWord = do
      w <- next >>= \case
        Word w -> pure w
        Special _ -> empty
      Scope {..} <- ask
      let (qualifier, x) = splitQualifier w
      if
        | w == "_" -> pure PWild
        | w `S.member` bound -> pure (PVar w)
        | w `elem` ["Set", "Prop"] || isSort w -> pure PSet
        | w `elem` keywords -> empty
        | T.all isDigit w -> pure (PNat (read (T.unpack w)))
        | isVariable w -> pure (PVar w)
        -- @+@ is a constructor of @Data.Sign@, but @x + y@ is an addition.
        | M.member x operators -> empty
        | M.member x known -> PConst <$> constant qualifier x
        | otherwise -> pure (PUnknown w)
    isSort w = maybe False (T.all (`elem` ("₀₁₂₃₄₅₆₇₈₉ω" :: String))) (T.stripPrefix "Set" w)

-- | A single Latin or Greek letter with digits, subscripts and primes, or a
-- plural such as @xs@.
isVariable :: T.Text -> Bool
isVariable w = case T.uncons (fromMaybe w (T.stripPrefix "?" w)) of
  Just (c, rest) -> isLetter' c && T.all (`elem` suffixes) (fromMaybe rest (T.stripPrefix "s" rest))
  Nothing -> False
  where
    suffixes = "0123456789₀₁₂₃₄₅₆₇₈₉₊₋'′″" :: String
    isLetter' c = isAscii c && isAlpha c || (c >= 'α' && c <= 'ω') || c `elem` ("ΓΔΘΦΨΩ" :: String)

-- | The constant for a name, restricted to the modules named by a qualifier.
constant :: [T.Text] -> T.Text -> Parser Constant
constant qualifier x = do
  names <- asks (M.findWithDefault [] x . (.known))
  definitions <- asks (.definitions)
  let denotes = S.fromList [n.canonical | n <- names, qualifies n.modulePath]
  if S.null denotes && not (null names)
    then pure (named (T.intercalate "." (qualifier <> [x])))
    else
      pure
        Constant
          { written = T.intercalate "." (qualifier <> [x]),
            unfoldings =
              M.fromListWith
                (<>)
                [ (q, [(n, body)])
                | isRelation x,
                  (n, body) <- stripLams 0 <$> mapMaybe (`M.lookup` definitions) (S.toList denotes),
                  Opaque q <- [headTerm body]
                ],
            ..
          }
  where
    -- Unfold comparisons only. The body of a function such as @_++_@ may have
    -- more λs than the operator has arguments.
    isRelation op = case filter (/= Hole) (pieces op) of
      Part symbol' : _ -> T.any (== '_') op && fixity symbol' == (AssocNone, 4)
      _ -> False
    stripLams n = \case
      Lam _ t -> stripLams (n + 1 :: Int) t
      t -> (n, t)
    qualifies path = map alias qualifier `L.isSubsequenceOf` map alias (T.splitOn "." path)
    -- usual abbreviations of module names
    alias = \case
      "ℕ" -> "Nat"
      "ℤ" -> "Integer"
      "ℚ" -> "Rational"
      q -> q

apply :: Pattern -> [Pattern] -> Pattern
apply f [] = f
apply (PApp f xs) ys = PApp f (xs <> ys)
apply f xs = PApp f xs

-- | Parse @[NAME ... :] PATTERN, PATTERN, ...@.
parsePatterns :: Definitions -> [KnownName] -> T.Text -> Either PatternError Query
parsePatterns definitions names src = do
  let (substrings, body) = nameFilter (tokenize src)
  patterns <- traverse parsePart (splitCommas (existentials body))
  let unknown = nubOrd (concatMap (unknowns . partPattern) patterns)
      unresolved = nubOrd [c.written | c <- concatMap (constantsOf . partPattern) patterns, S.null c.denotes, not (builtin c)]
  unless (null (unknown <> unresolved)) $ Left (UnknownNames (unknown <> unresolved))
  when (null (concatMap (constantsOf . partPattern) patterns) && null substrings) $ Left NoConstant
  pure Query {names = substrings, bottom = (named "⊥") {denotes = S.fromList [n.canonical | n <- M.findWithDefault [] "⊥" known]}, ..}
  where
    scope = Scope {bound = S.empty, ..}
    known = M.fromListWith (flip (<>)) [(n.name, [n]) | n <- names]
    operators =
      M.fromListWith
        (flip (<>))
        [ (p, [(op, ps)])
        | op <- L.sortOn (Down . T.length) (M.keys known <> special),
          T.any (== '_') op,
          let ps = pieces op,
          Part p : _ <- [filter (/= Hole) ps],
          not (isVariable p) || infixLetter p
        ]
    -- n C k is a binomial coefficient, but P in All P xs is a variable: a
    -- letter is an operator if it only occurs after possible left arguments
    infixLetter p = and [maybe False leftArgument before | (before, Word w) <- zip (Nothing : map Just tokens) tokens, w == p]
    tokens = snd (nameFilter (tokenize src))
    leftArgument = \case
      Word w -> w == "_" || isVariable w || T.all isDigit w
      Special c -> c `elem` (")}⦄" :: String)
    -- defined by syntax declarations, which the index does not contain
    special = ["_,_" | "_,_" `M.notMember` known]

    -- @∃ i, P@, as in other proof assistants, is @∃ λ i → P@
    existentials = \case
      Word "∃" : ts
        | (xs@(_ : _), Word "," : rest) <- break (== Word ",") ts,
          all variable xs ->
            concat [[Word "∃", Word "λ", x, Word "→"] | x <- xs] <> existentials rest
      t : ts -> t : existentials ts
      [] -> []
    variable = \case Word w -> T.length w <= 2 && T.all isLower (T.take 1 w); _ -> False

    nameFilter ts = case break (== Word ":") ts of
      (before, _ : after) | all isName before -> ([w | Word w <- before], after)
      _ -> ([], ts)
    isName = \case Word w -> w `notElem` keywords; _ -> False

    parsePart ts = case ts of
      Word "⊢" : rest -> Whole <$> run rest
      _ -> do
        p <- run ts
        pure $ case p of
          PPi {} -> Whole p
          _ -> Anywhere p
    run ts = case [p | (p, []) <- runStateT (runReaderT (pLambda `orElse` pType) scope) ts] of
      p : _ -> Right p
      [] -> Left $ case unknownWords ts of
        [] -> SyntaxError
        ws -> UnknownNames ws
    -- approximates the bound names by the words before a colon or in braces
    unknownWords ts =
      nubOrd
        [ w
        | Word w <- ts,
          let x = snd (splitQualifier w),
          w `notElem` keywords,
          not (isVariable w),
          not (T.all isDigit w),
          x `M.notMember` known,
          x `notElem` allParts,
          Word w `notElem` binders ts
        ]
    allParts = [p | ops <- M.elems operators, (_, ps) <- ops, Part p <- ps]
    binders = \case
      Special c : ts | c `elem` ("({⦃" :: String) -> takeWhile isWord ts <> binders ts
      Word "∀" : ts -> takeWhile isWord ts <> binders ts
      Word "λ" : ts -> takeWhile isWord ts <> binders ts
      _ : ts -> binders ts
      [] -> []
    isWord = \case Word w -> w `notElem` (":" : keywords); _ -> False

-- | Split at the commas outside parentheses.
splitCommas :: [Token] -> [[Token]]
splitCommas = filter (not . null) . go (0 :: Int) []
  where
    go depth acc = \case
      [] -> [reverse acc]
      Word "," : ts | depth == 0 -> reverse acc : go 0 [] ts
      t@(Special c) : ts
        | c `elem` ("({⦃" :: String) -> go (depth + 1) (t : acc) ts
        | c `elem` (")}⦄" :: String) -> go (depth - 1) (t : acc) ts
      t : ts -> go depth (t : acc) ts

partPattern :: Part -> Pattern
partPattern = \case Whole p -> p; Anywhere p -> p

subpatterns :: Pattern -> [Pattern]
subpatterns p =
  p : case p of
    PApp f xs -> concatMap subpatterns (f : xs)
    PPi _ a b -> subpatterns a <> subpatterns b
    PLam _ b -> subpatterns b
    _ -> []

constantsOf :: Pattern -> [Constant]
constantsOf p = [c | PConst c <- subpatterns p]

unknowns :: Pattern -> [T.Text]
unknowns p = [x | PUnknown x <- subpatterns p]

-- | Products and pairs are part of Aegle's term language, so a statement need
-- not contain their names.
builtin :: Constant -> Bool
builtin c = isSigma c || isPair c || isProj1 c || isProj2 c || c == sigmaMark

isSigma, isPair, isProj1, isProj2 :: Constant -> Bool
isSigma c = c.written `elem` ["Σ", "∃", "_×_", "Σ-syntax", "∃-syntax"]
isPair c = c.written == "_,_"
isProj1 c = c.written `elem` ["proj₁", "fst"]
isProj2 c = c.written `elem` ["proj₂", "snd"]

-- | A matching statement mentions one name of each of these groups. Negation is
-- not among them because a negated relation does not mention it.
requiredNames :: Query -> [[T.Text]]
requiredNames q =
  nubOrd
    [ nubOrd $ snd (splitQualifier c.written) : [coerce d.name | d <- S.toList c.denotes <> M.keys c.unfoldings]
    | part <- q.patterns,
      c <- constantsOf (partPattern part),
      not (builtin c || isNot c || c.written == "⊥")
    ]

-- | Unfold the usual abbreviations, such as @x ≱ y@ to @y ≤ x → ⊥@. The index
-- keeps an unfolded form of each statement for comparison.
unfoldQuery :: Query -> Query
unfoldQuery q = q {patterns = part <$> q.patterns}
  where
    part = \case Whole p -> Whole (go p); Anywhere p -> Anywhere (go p)
    go = \case
      PApp (PConst c) args@[a, b] -> case snd (splitQualifier c.written) of
        "_≢_" -> negation (relation "_≡_" a b)
        "_≰_" -> negation (relation "_≤_" a b)
        "_≮_" -> negation (relation "_<_" a b)
        "_≱_" -> negation (relation "_≤_" b a)
        "_≯_" -> negation (relation "_<_" b a)
        "_∤_" -> negation (relation "_∣_" a b)
        "_∉_" -> negation (relation "_∈_" a b)
        "_≥_" -> relation "_≤_" b a
        "_>_" -> relation "_<_" b a
        _ -> PApp (PConst c) (go <$> args)
      PApp (PConst c) [a] | isNot c -> negation (go a)
      PApp f args -> PApp (go f) (go <$> args)
      PPi x a b -> PPi x (go a) (go b)
      PLam x b -> PLam x (go b)
      p -> p
    negation a = PPi "_" a (PConst q.bottom)
    relation op a b = PApp (PConst (named op)) [go a, go b]

-- | The query with the operands of some sums, products, maxima and minima
-- exchanged, fewest exchanges first. At most five operations are considered,
-- so there are at most 31 variants. The operation need not be commutative: a
-- match is a statement to look at, as with exchanged sides of an equation.
commutedQueries :: Query -> [Query]
commutedQueries q =
  nubOrdOn (map partPattern . (.patterns)) $
    drop 1 [q {patterns = ps} | (_, ps) <- L.sortOn fst (go q.patterns)]
  where
    go ps = [(n, ps') | (ps', (n, _)) <- runStateT (traverse part ps) (0 :: Int, 5 :: Int)]
    part = \case Whole p -> Whole <$> variants p; Anywhere p -> Anywhere <$> variants p
    variants = \case
      PApp (PConst c) [a, b] | snd (splitQualifier c.written) `elem` commutative -> do
        (n, budget) <- get
        exchange <- if budget > 0 && a /= b then lift [False, True] else pure False
        put (if exchange then n + 1 else n, budget - 1)
        a' <- variants a
        b' <- variants b
        pure $ PApp (PConst c) (if exchange then [b', a'] else [a', b'])
      PApp f args -> PApp <$> variants f <*> traverse variants args
      PPi x a b -> PPi x <$> variants a <*> variants b
      PLam x b -> PLam x <$> variants b
      p -> pure p
    commutative = ["_+_", "_*_", "_⊔_", "_⊓_"]

-- | @m / n@ and @m % n@ may end with an instance argument, a proof that n is
-- not zero, which the pattern does not show.
isDivision :: Constant -> Bool
isDivision c = T.any (`elem` ("/%÷" :: String)) op || op `elem` ["_div_", "_mod_", "_divMod_"]
  where
    op = snd (splitQualifier c.written)

isNot :: Constant -> Bool
isNot c = snd (splitQualifier c.written) == "¬_"

--------------------------------------------------------------------------------
-- Matching

-- | Smaller is better.
data Rank = Rank
  { -- | 0 in the conclusion, 1 as a hypothesis, 2 elsewhere.
    place :: Int,
    -- | How many variables stand for the same term as another one.
    coincident :: Int,
    -- | The sides of an equation were exchanged.
    reversed :: Bool,
    -- | The operands of a commutative operation were exchanged.
    commuted :: Bool,
    -- | Variables whose type could not be compared with the pattern.
    unchecked :: Int,
    -- | Hypotheses that the pattern does not mention.
    extraHypotheses :: Int,
    size :: Int
  }
  deriving stock (Eq, Ord, Show)

-- | The bodies of the definitions that may be unfolded.
type Definitions = M.Map QName Term

type Subst = M.Map T.Text Value

-- | A statement with some of its hypotheses split off. A hypothesis is the
-- variable of its position.
data View = View
  { hypotheses :: [(Int, Value)],
    conclusion :: Value
  }

-- | The ways to read a statement: as written, then with the definition at the
-- head of the conclusion unfolded again and again. For example
-- @Commutative _+_@ is also @∀ x y → x + y ≡ y + x@.
views :: Definitions -> Value -> [View]
views defs = go (8 :: Int) 0 []
  where
    go fuel d hyps = \case
      VPi _ a b -> go fuel (d + 1) ((d, a) : hyps) (b (var d))
      v -> View (reverse hyps) v : if fuel > 0 then maybe [] (go (fuel - 1) d hyps) (unfold defs v) else []

var :: Int -> Value
var d = VVar (Level d)

unfold :: Definitions -> Value -> Maybe Value
unfold defs = \case
  VNe (HOpaque q) sp -> (`applySpine` sp) . eval [] <$> M.lookup q defs
  _ -> Nothing
  where
    applySpine f = \case
      SNil -> f
      SApp sp u -> applySpine f sp $$ u
      SProj1 sp -> vProj1 (applySpine f sp)
      SProj2 sp -> vProj2 (applySpine f sp)

-- | Match all parts of a query against a statement. The parts are independent:
-- a variable may stand for different terms in different parts.
matchQuery :: Definitions -> Query -> Term -> Maybe Rank
matchQuery defs q statement = combine <$> traverse (listToMaybe . part) q.patterns
  where
    vs = views defs (eval [] statement)

    combine rs =
      Rank
        { place = foldl' max 0 [r.place | r <- rs],
          reversed = or [r.reversed | r <- rs],
          commuted = or [r.commuted | r <- rs],
          coincident = sum [r.coincident | r <- rs],
          unchecked = sum [r.unchecked | r <- rs],
          extraHypotheses = foldl' max 0 [r.extraHypotheses | r <- rs],
          size = termSize statement
        }

    part = \case
      Whole p -> concatMap (matchWhole defs p) vs
      Anywhere p -> do
        (place, defs', candidates) <-
          [(0, defs, [(length v.hypotheses, v.conclusion) | v <- vs]), (1, defs, concatMap (.hypotheses) (take 1 (reverse vs)))]
            -- the subterms of the statement as written
            <> [(2, M.empty, concat [subterms d a | v <- take 1 vs, (d, a) <- v.hypotheses <> [(length v.hypotheses, v.conclusion)]])]
        (reversed, p) <- (False, p) : [(True, p') | place == 0, Just p' <- [flipEquation p]]
        (d, t) <- candidates
        subst <- match defs' d p t M.empty
        pure Rank {coincident = coincidences subst, commuted = False, unchecked = 0, extraHypotheses = 0, size = 0, ..}

-- | Match a pattern against a whole statement: the conclusions must match, and
-- each premise of the pattern must match a different hypothesis, in any order.
-- The statement may have further hypotheses.
matchWhole :: Definitions -> Pattern -> View -> [Rank]
matchWhole defs p View {..} = do
  let (binders, premises, target) = telescope p
  (reversed, subst) <-
    ((False,) <$> match defs depth target conclusion M.empty)
      <> [(True, s) | Just target' <- [flipEquation target], s <- match defs depth target' conclusion M.empty]
  (subst, used) <- foldM premise (subst, S.empty) premises
  (subst, used, unchecked) <- foldM binder (subst, used, 0) binders
  let extraHypotheses = length [() | (i, a) <- hypotheses, not (isU a), i `S.notMember` used, i `S.notMember` mentioned]
  pure Rank {place = 0, coincident = coincidences subst, commuted = False, size = 0, ..}
  where
    depth = length hypotheses

    premise (subst, used) a = do
      (i, t) <- hypotheses
      guard $ i `S.notMember` used
      (,S.insert i used) <$> match defs i a t subst

    -- A bound variable of the pattern stands for a term of the statement. If
    -- that is a variable too, its type must match.
    binder (subst, used, unchecked) (x, a) = case M.lookup x subst of
      _ | a == PWild -> pure (subst, used, unchecked)
      Nothing -> do
        (i, t) <- hypotheses
        guard $ i `S.notMember` used
        s <- match defs i a t subst
        pure (M.insert x (var i) s, S.insert i used, unchecked)
      Just (VNe (HRigid (Level i)) SNil)
        | Just t <- lookup i hypotheses -> (,used,unchecked) <$> match defs i a t subst
      Just _ -> pure (subst, used, unchecked + 1)

    -- the variables on which a type depends
    mentioned =
      S.fromList
        [ d - 1 - i
        | (d, a) <- hypotheses <> [(depth, conclusion)],
          Index i <- S.toList (freeVars (quote (Level d) a))
        ]
    isU = \case VU -> True; _ -> False

    -- the binders, the premises and the conclusion of a pattern
    telescope = \case
      PPi x a b
        | x == "_" || (x `S.notMember` patternVars b && a /= PWild && a /= PSet) -> (bs, a : ps, c)
        | otherwise -> ((x, a) : bs, ps, c)
        where
          (bs, ps, c) = telescope b
      c -> ([], [], c)

-- | @map f xs ≡ map g xs@ is about two functions, so a statement that has one
-- function in both places is a worse match.
coincidences :: Subst -> Int
coincidences subst = M.size subst - S.size (S.fromList (quote (Level 10000) <$> M.elems subst))

patternVars :: Pattern -> S.Set T.Text
patternVars p = S.fromList [x | PVar x <- subpatterns p]

flipEquation :: Pattern -> Maybe Pattern
flipEquation = \case
  PApp (PConst c) [a, b] | snd (splitQualifier c.written) `elem` ["_≡_", "_≈_"] -> Just (PApp (PConst c) [b, a])
  _ -> Nothing

-- | The subterms with the number of binders above each of them.
subterms :: Int -> Value -> [(Int, Value)]
subterms d v =
  (d, v) : case v of
    VPi _ a b -> subterms d a <> subterms (d + 1) (b (var d))
    VSigma _ a b -> subterms d a <> subterms (d + 1) (b (var d))
    VLam _ b -> subterms (d + 1) (b (var d))
    VPair a b -> subterms d a <> subterms d b
    VNe _ sp -> spine sp
    VU -> []
  where
    spine = \case
      SNil -> []
      SApp sp u -> spine sp <> subterms d u
      SProj1 sp -> spine sp
      SProj2 sp -> spine sp

-- | Split a neutral term into a head and its last arguments.
splitArgs :: Value -> (Value, [Value])
splitArgs = \case
  VNe h sp -> let (sp', args) = go [] sp in (VNe h sp', args)
  v -> (v, [])
  where
    go args = \case
      SApp sp u -> go (u : args) sp
      sp -> (sp, args)

-- | All ways to match a pattern against a term under the given number of
-- binders. A definition in the term is unfolded if the pattern has something
-- else in its place.
match :: Definitions -> Int -> Pattern -> Value -> Subst -> [Subst]
match defs d p t subst = case p of
  PWild -> [subst]
  PVar x -> case M.lookup x subst of
    Just u -> [subst | quote' u == quote' t]
    Nothing -> [M.insert x t subst]
  PSet | VU <- t -> [subst]
  PNat n -> case numeral n t of
    Just () -> [subst]
    Nothing -> unfolded
  -- The statement may give implicit arguments to an unapplied constant.
  PConst c
    | Just _ <- constantArgs c -> [subst]
    -- the stored definitions are unfolded, so @⊥@ may appear as its definition
    | t' <- quote' t, any (\body -> quote' (eval [] body) == t') (mapMaybe (`M.lookup` defs) (S.toList c.denotes)) -> [subst]
  PApp (PConst c) args
    | Just args' <- constantArgs c ->
        if T.any (== '_') c.written then operands c args args' subst else align (reverse args) (reverse args') subst
    | s@(_ : _) <- special c args -> s
    | s@(_ : _) <- unfolded -> s
    | (VNe (HOpaque q) SNil, _) <- splitArgs t -> do
        (n, body) <- M.findWithDefault [] q c.unfoldings
        guard $ n >= length args
        match defs d (instantiate (reverse args <> replicate (n - length args) PWild) body) t subst
  PApp f args
    | isHead f,
      (h, args') <- splitArgs t,
      (extra, shown) <- splitAt (length args' - length args) args',
      length shown == length args ->
        match defs d f (foldl' ($$) h extra) subst >>= suffix args shown
  PPi x a b | VPi _ a' b' <- t -> match defs d a a' subst >>= under x b (b' (var d))
  PLam x b
    | VLam _ b' <- t -> under x b (b' (var d)) subst
    | VNe {} <- t -> under x b (t $$ var d) subst
  _ -> unfolded
  where
    unfolded = maybe [] (\t' -> match defs d p t' subst) (unfold defs t)
    quote' = anonymous . quote (Level d)
    isHead = \case PVar _ -> True; PWild -> True; _ -> False

    constantArgs c = case splitArgs t of
      (VNe (HOpaque q) SNil, args) | c `covers` q -> Just args
      _ -> Nothing

    under x b t' s
      | x == "_" = match defs (d + 1) b t' s
      | otherwise = M.alter (const (M.lookup x s)) x <$> match defs (d + 1) b t' (M.insert x (var d) s)

    operands c ps ts s
      | isDivision c, length ts > length ps = suffix ps (L.init ts) s <> suffix ps ts s
      | otherwise = suffix ps ts s

    -- The arguments that an operator does not show come first.
    suffix ps ts s
      | length ts < length ps = []
      | otherwise = foldM (\s (p, t) -> match defs d p t s) s (zip ps (drop (length ts - length ps) ts))

    -- Skip the arguments that the pattern does not mention, from the last one.
    align [] _ s = [s]
    align _ [] _ = []
    align (p : ps) (u : us) s = (match defs d p u s >>= align ps us) <> align (p : ps) us s

    special c args
      | isSigma c, VSigma _ a b <- t = case args of
          [PLam x b'] -> under x b' (b (var d)) subst
          [a', PLam x b'] -> match defs d a' a subst >>= under x b' (b (var d))
          [a', b'] | c.written == "_×_" -> match defs d a' a subst >>= match defs (d + 1) b' (b (var d))
          _ -> []
      | c == sigmaMark, [p] <- args = match defs d p t subst
      | isPair c, VPair a b <- t, [a', b'] <- args = match defs d a' a subst >>= match defs d b' b
      | isProj1 c, VNe h (SProj1 sp) <- t, [a'] <- args = match defs d a' (VNe h sp) subst
      | isProj2 c, VNe h (SProj2 sp) <- t, [a'] <- args = match defs d a' (VNe h sp) subst
      | otherwise = []

-- | The pattern of a definition's body for the given arguments, last one first.
-- For example @y < x@ on natural numbers becomes @suc y ≤ x@.
instantiate :: [Pattern] -> Term -> Pattern
instantiate env = \case
  Var (Index i) -> env !! i
  Opaque q -> PConst (Constant (coerce q.name) (S.singleton q) M.empty)
  U -> PSet
  Pi _ a b -> PPi x (instantiate env a) (instantiate (PVar x : env) b)
  Lam _ t -> PLam x (instantiate (PVar x : env) t)
  App t u -> apply (instantiate env t) [instantiate env u]
  Sigma _ a b -> apply (PConst sigmaConstant) [instantiate env a, PLam x (instantiate (PVar x : env) b)]
  Pair t u -> apply (PConst (named "_,_")) [instantiate env t, instantiate env u]
  Proj1 t -> apply (PConst (named "proj₁")) [instantiate env t]
  Proj2 t -> apply (PConst (named "proj₂")) [instantiate env t]
  where
    -- a name that no query can contain
    x = "bound " <> T.pack (show (length env))

-- | Drop the names of bound variables.
anonymous :: Term -> Term
anonymous = \case
  Pi _ a b -> Pi "_" (anonymous a) (anonymous b)
  Lam _ t -> Lam "_" (anonymous t)
  Sigma _ a b -> Sigma "_" (anonymous a) (anonymous b)
  App t u -> App (anonymous t) (anonymous u)
  Pair t u -> Pair (anonymous t) (anonymous u)
  Proj1 t -> Proj1 (anonymous t)
  Proj2 t -> Proj2 (anonymous t)
  t -> t

covers :: Constant -> QName -> Bool
covers c q = q `S.member` c.denotes || (null qualifier && coerce q.name == x)
  where
    (qualifier, x) = splitQualifier c.written

numeral :: Integer -> Value -> Maybe ()
numeral n = \case
  VNe (HOpaque q) SNil -> guard $ (n == 0 && q.name == "zero") || coerce q.name == T.pack (show n)
  VNe (HOpaque q) (SApp SNil t) | q.name == "suc", n > 0 -> numeral (n - 1) t
  _ -> Nothing

--------------------------------------------------------------------------------
-- Prettyprinting

-- | Shows how a pattern was read, with every operator application in parentheses.
instance Pretty Pattern where
  pretty = go False
    where
      go inner = \case
        PWild -> "_"
        PVar x -> pretty x
        PConst c -> pretty c.written
        PNat n -> pretty n
        PSet -> "Set"
        PUnknown x -> pretty x
        PApp (PConst c) args
          | (qualifier, op) <- splitQualifier c.written,
            T.any (== '_') op,
            length (filter (== Hole) (pieces op)) == length args ->
              wrap inner $ pretty (T.concat (map (<> ".") qualifier)) <> hsep (fill (pieces op) args)
          | c == sigmaMark, [p] <- args -> go inner p
        PApp f args -> wrap inner $ hsep (go True <$> (f : args))
        PPi "_" a b -> wrap inner $ go (isPi a) a <+> "→" <+> go False b
        PPi x a b -> wrap inner $ parens' (pretty x <+> ":" <+> go False a) <+> "→" <+> go False b
        PLam x b -> wrap inner $ "λ" <+> pretty x <+> "→" <+> go False b
      isPi = \case PPi {} -> True; _ -> False
      fill (Hole : ps) (a : as) = go True a : fill ps as
      fill (Part p : ps) as = pretty p : fill ps as
      fill _ _ = []
      wrap b = if b then parens' else id
      parens' x = "(" <> x <> ")"

instance Pretty Query where
  pretty q = foldMap ((<> space) . pretty) q.names <> (if null q.names then mempty else ": ") <> hsep (punctuate "," (map part q.patterns))
    where
      part = \case
        Whole p@PPi {} -> pretty p
        Whole p -> "⊢" <+> pretty p
        Anywhere p -> pretty p
