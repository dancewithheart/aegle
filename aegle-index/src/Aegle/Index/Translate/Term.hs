{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

module Aegle.Index.Translate.Term
  ( translateTerm,
    translateType,
  )
where

import Aegle.Core.Term qualified as TS
import Aegle.Index.Translate
import Aegle.Index.Translate.Name
import Aegle.Index.Utils
import Aegle.Prelude
import Agda.Compiler.Backend hiding (Args)
import Agda.Syntax.Common
import Agda.Syntax.Common.Pretty (prettyShow)
import Agda.Syntax.Internal hiding (arity, termSize)
import Agda.Syntax.Literal
import Agda.TypeChecking.Datatypes
import Agda.TypeChecking.Free
import Agda.TypeChecking.Pretty
import Agda.TypeChecking.ProjectionLike
import Agda.TypeChecking.ReconstructParameters ()
import Agda.TypeChecking.Records
import Agda.TypeChecking.Reduce
import Agda.TypeChecking.Substitute as Agda
import Agda.TypeChecking.Telescope
import Agda.Utils.Function
import Agda.Utils.Impossible (__IMPOSSIBLE__)
import Agda.Utils.Monad
import Aegle.Core.Name qualified as TS
import Data.Set qualified as S
import Data.Text qualified as T

--------------------------------------------------------------------------------
-- Agda Internal term/type to our Term

-- | Translate a @Type@.
translateType :: Type -> Transl TS.Term
translateType ty = translateTerm (Agda.sort $ getSort ty) ty.unEl

-- | Translate a @Term@ of a given @Type@. Reduce transparent definitions.
translateTerm :: Type -> Term -> Transl TS.Term
translateTerm ty = \case
  v@(Def _ (_ : _)) -> memoized v $ translateNode ty v
  v -> translateNode ty v

translateNode :: Type -> Term -> Transl TS.Term
translateNode ty v = do
  v <- evaluateField =<< reduceTransparentDef =<< instantiate v

  let bad s t =
        aegleError
          $ vcat
            [ "cannot compile" <+> text (s ++ ":"),
              nest 2 $ prettyTCM t
            ]

      reduced = \case
        Sort _ -> pure TS.U
        Pi a b ->
          ifM
            (isErasable a.unDom)
            do underAbstraction a b translateType
            do
              a' <- translateType a.unDom
              let name = if isBinderUsed b then realName b.absName else "_"
              addContextAndRenaming (name, a)
                $ TS.Pi (fromString name) a'
                <$> translateType (absBody b)
        Var i es -> do
          ty <- typeOfBV i
          translateSpined (translateVar i ty) (Var i) ty es
        Def f es -> maybeUnfoldCopy f es (translateTerm ty) \f es -> do
          def <- getConstInfo f
          let ty = def.defType
              f' = def.defName
          translateSpined (translateDef f' ty) (Def f') ty es
        Con ch ci es -> do
          Just ((_, _, pars), ty) <- getConType ch ty
          translateSpined (translateCon ch ci ty pars) (Con ch ci) ty es
        Lam info b -> translateLam ty (lamArgInfo info) b
        Lit x -> translateLit x
        v@MetaV {} -> bad "unsolved metavariable" v
        v@DontCare {} -> bad "irrelevant term" v
        v@Dummy {} -> bad "dummy term" v
        Level {} -> __IMPOSSIBLE__

  projView v >>= \case
    ProjectionView f a es ->
      maybeUnfoldCopy f (Apply a : es) (translateTerm ty) \f es ->
        droppedParameters f es >>= \case
          Just pars -> do
            def <- getConstInfo f
            let f' = def.defName
                -- the head applied to some of the arguments, as Agda stores it
                head' = Def f' . drop (length pars)
            translateSpined (translateDef f' def.defType) head' def.defType (map Apply pars <> es)
          Nothing -> reduced =<< reduceProjectionLike v
    _ -> reduced v

-- | Replace a field of a known record by its value if that is a definition or a
-- variable applied to arguments: @_≲_ ≤-totalPreorder x y@ becomes @x ≤ y@. The
-- standard library states the laws of ⊓ and ⊔ on numbers with such fields.
-- Only the record is unfolded, not its arguments. If the value is something
-- else, such as a λ without arguments, the field keeps its name.
evaluateField :: Term -> Transl Term
evaluateField v = go (20 :: Int) v
  where
    go n = \case
      Def f es
        | any isField es ->
            if n == 0
              then pure v
              else do
                w <- locallyReduceDefs (OnlyReduceDefs (S.singleton f)) (reduce (Def f es))
                case w of
                  Def g _ | g /= f -> go (n - 1) w
                  Var _ _ -> pure w
                  _ -> pure v
      w -> pure w
    isField = \case
      Proj {} -> True
      _ -> False

-- | Agda calls a function projection-like if its first arguments are the
-- parameters of the type of the next one, as in a module over a ring:
-- @{c ℓ} (R : CommutativeRing c ℓ)@. Applications omit these arguments. Recover
-- them from the type of the next argument, so that the function need not be
-- unfolded. The result is 'Nothing' for projections and if the type is unknown.
droppedParameters :: QName -> Elims -> Transl (Maybe [Arg Term])
droppedParameters f = \case
  Apply a : _ ->
    isProjection f >>= \case
      Just Projection {projProper = Nothing, projIndex = n}
        | n <= 1 -> pure (Just [])
        | otherwise ->
            neutralType (unArg a) >>= traverse reduce >>= \case
              Just (unEl -> Def d es)
                | Just args <- allApplyElims es,
                  length args >= n - 1 ->
                    ifM (eligibleForProjectionLike d) (pure (Just (take (n - 1) args))) (pure Nothing)
              _ -> pure Nothing
      _ -> pure Nothing
  _ -> pure Nothing

-- | The type of a variable or a definition applied to arguments.
neutralType :: Term -> Transl (Maybe Type)
neutralType = \case
  Var i es -> do
    ty <- typeOfBV i
    Just <$> go (Var i) ty es
  Def f es -> do
    ty <- (.defType) <$> getConstInfo f
    isProjection f >>= \case
      Just p | p.projIndex > 0 -> droppedParameters f es >>= traverse \pars -> go (Def f . drop (length pars)) ty (map Apply pars <> es)
      _ -> Just <$> go (Def f) ty es
  _ -> pure Nothing
  where
    go tm ty = \case
      [] -> pure ty
      e@(Proj o q) : es -> do
        ty' <- shouldBeProjectible (tm []) ty o q
        go (tm . (e :)) ty' es
      e@(Apply (unArg -> x)) : es -> do
        (_, b) <- mustBePi ty
        go (tm . (e :)) (absApp b x) es
      IApply {} : _ -> aegleError "cannot compile interval application"

translateVar :: Int -> Type -> [Term] -> Transl TS.Term
translateVar i ty args = do
  i <- translateDBVar i
  translateApp (TS.Var i) ty args

translateDef :: QName -> Type -> [Term] -> Transl TS.Term
translateDef f ty args = case prettyShow f of
  "Agda.Builtin.Sigma.Σ" -> translateSigma ty args
  "Agda.Builtin.Sigma._,_" -> translatePair ty args
  "Agda.Builtin.Sigma.fst" -> translateFst ty args
  "Agda.Builtin.Sigma.snd" -> translateSnd ty args
  _ -> do
    name <- translateQName f
    translateApp (TS.Opaque name) ty args

translateSigma :: Type -> [Term] -> Transl TS.Term
translateSigma ty args =
  translateArgs ty args >>= \case
    -- fully applied
    [a, TS.Lam x b] -> do
      let x' = if 0 `S.member` TS.freeVars b then x else "_"
      pure $ TS.Sigma x' a b
    [a, b] -> pure $ TS.Sigma "x" a $ TS.weakenBy 1 b `TS.App` TS.Var 0
    -- partially applied
    [a] -> pure $ TS.Lam "B" $ TS.Sigma "x" a (TS.Var 0)
    -- unapplied
    [] -> pure $ TS.Lam "A" $ TS.Lam "B" $ TS.Sigma "x" (TS.Var 1) (TS.Var 0)
    _ -> aegleError "Ill-formed sigma"

translatePair :: Type -> [Term] -> Transl TS.Term
translatePair ty args =
  translateArgs ty args >>= \case
    -- fully applied
    [a, b] -> pure $ TS.Pair a b
    -- partially applied
    [a] -> pure $ TS.Lam "x" $ TS.Pair a (TS.Var 0)
    -- unapplied
    [] -> pure $ TS.Lam "x" $ TS.Lam "y" $ TS.Pair (TS.Var 1) (TS.Var 0)
    _ -> aegleError "Ill-formed pair construction"

translateFst :: Type -> [Term] -> Transl TS.Term
translateFst ty args =
  translateArgs ty args >>= \case
    -- fully applied
    p : es -> pure $! foldl' TS.App (TS.Proj1 p) es
    -- unapplied
    [] -> pure $ TS.Lam "p" $ TS.Proj1 (TS.Var 0)

translateSnd :: Type -> [Term] -> Transl TS.Term
translateSnd ty args =
  translateArgs ty args >>= \case
    -- fully applied
    p : es -> pure $! foldl' TS.App (TS.Proj2 p) es
    -- unapplied
    [] -> pure $ TS.Lam "p" $ TS.Proj2 (TS.Var 0)

translateCon :: ConHead -> ConInfo -> Type -> Args -> [Term] -> Transl TS.Term
translateCon ch i ty pars args = do
  let c = ch.conName
  conDef <- getConstInfo c
  let Constructor {..} = conDef.theDef
  if defCopy conDef
    then translateCon conSrcCon i ty pars args
    else do
      name <- translateQName conSrcCon.conName
      dataDef <- getConstInfo conData
      -- For making parameters explicit
      -- e.g) Builtin.List._∷_ x xs -> Builtin.List._∷_ A x xs
      -- TODO: Reuse things from Agda.TypeChecking.ReconstructParameters
      t <- translateApp (TS.Opaque name) dataDef.defType $ map unArg pars
      translateApp t ty args

translateSpined ::
  ([Term] -> Transl TS.Term) ->
  (Elims -> Term) ->
  Type ->
  Elims ->
  Transl TS.Term
translateSpined c tm ty = \case
  [] -> c []
  e@(Proj o q) : es -> do
    let t = tm []
    ty' <- shouldBeProjectible t ty o q
    translateSpined (translateProj q ty t ty') (tm . (e :)) ty' es
  e@(Apply (unArg -> x)) : es -> do
    (_, b) <- mustBePi ty
    translateSpined (c . (x :)) (tm . (e :)) (absApp b x) es
  e@IApply {} : _ ->
    aegleError
      $ vcat ["cannot compile interval application:", nest 2 $ prettyTCM e]

translateProj ::
  QName ->
  Type ->
  Term ->
  Type ->
  [Term] ->
  Transl TS.Term
translateProj q tty t ty args = do
  name <- translateQName q
  arg <- translateTerm tty t
  translateApp (TS.Opaque name `TS.App` arg) ty args

translateApp :: TS.Term -> Type -> [Term] -> Transl TS.Term
translateApp f ty args = do
  args <- translateArgs ty args
  pure $! foldl' TS.App f args

translateArgs :: Type -> [Term] -> Transl [TS.Term]
translateArgs ty args = snd <$> translateArgs' ty args

translateArgs' :: Type -> [Term] -> Transl (Type, [TS.Term])
translateArgs' ty = \case
  [] -> pure (ty, [])
  (x : xs) -> do
    (a, b) <- mustBePi ty
    let rest = translateArgs' (absApp b x) xs
    ifM
      (isErasable a.unDom)
      do rest
      do
        x <- translateTerm a.unDom x
        (ty, xs) <- rest
        pure (ty, x : xs)

translateLam :: Type -> ArgInfo -> Abs Term -> Transl TS.Term
translateLam ty _argi abs = do
  (dom, cod) <- mustBePi ty
  let name = realName abs.absName
      ctxElt = (name, dom)
  ifM
    (isErasable dom.unDom)
    do addContext ctxElt $ translateTerm (absBody cod) (absBody abs)
    do
      addContextAndRenaming ctxElt
        $ TS.Lam (fromString name)
        <$> translateTerm (absBody cod) (absBody abs)

-- | Natural-number literals up to this bound are translated in unary
-- (@suc (suc … zero)@), so that they match @suc@ patterns in queries. Larger
-- literals become opaque constants: a unary 8380415 has millions of nodes.
maxUnaryNatLiteral :: Integer
maxUnaryNatLiteral = 1024

translateLit :: Literal -> Transl TS.Term
translateLit = \case
  LitNat n -> do
    zero <- translateQName =<< getBuiltinName_ BuiltinZero
    suc <- translateQName =<< getBuiltinName_ BuiltinSuc
    pure
      if n <= maxUnaryNatLiteral
        then iterate' n (TS.Opaque suc `TS.App`) (TS.Opaque zero)
        else -- an opaque constant named by the numeral, next to `zero`
          TS.Opaque zero {TS.name = TS.Name (T.pack (show n))}
  x@LitString {} -> constant BuiltinString x
  x@LitChar {} -> constant BuiltinChar x
  x@LitFloat {} -> constant BuiltinFloat x
  x@LitWord64 {} -> constant BuiltinWord64 x
  x@LitQName {} -> constant BuiltinQName x
  x@LitMeta {} -> constant BuiltinAgdaMeta x
  where
    -- an opaque constant named by the literal, next to its type
    constant builtin x = do
      ty <- translateQName =<< getBuiltinName_ builtin
      pure $ TS.Opaque ty {TS.name = TS.Name (T.pack (prettyShow x))}
