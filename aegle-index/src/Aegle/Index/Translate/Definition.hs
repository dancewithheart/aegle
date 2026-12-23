module Aegle.Index.Translate.Definition
  ( translateDefinition
  , isIndexableDefinition
  )
where

import Aegle.Core.Isomorphism qualified as TS
import Aegle.Core.Name qualified as TS
import Aegle.Core.Term qualified as TS
import Aegle.Database.Backend qualified as TS
import Aegle.Database.Feature qualified as TS
import Aegle.Index.Translate
import Aegle.Index.Translate.Name
import Aegle.Index.Translate.Term
import Aegle.Index.Translate.TransparentDef
import Aegle.Index.Utils
import Aegle.Prelude
import Agda.Compiler.Backend
import Agda.Syntax.Internal (ConHead (..), Term (Con, Def, Lam), unAbs)
import Agda.Syntax.Position
import Agda.TypeChecking.Reduce (reduceDefCopy)
import Agda.Utils.Monad hiding (guard, unless)

--------------------------------------------------------------------------------

translateDefinition :: Definition -> Transl (Maybe TS.Definition)
translateDefinition def = setCurrentRangeQ def.defName do
  ifNotM (isIndexableDefinition def) (pure Nothing) case def.theDef of
    AxiomDefn {} -> Just <$> translateToAxiom def
    AbstractDefn {} -> Just <$> translateToAxiom def
    FunctionDefn {} -> Just <$> translateFunDef def
    DatatypeDefn {} -> Just <$> translateToAxiom def
    RecordDefn {} -> Just <$> translateToAxiom def
    ConstructorDefn {} -> Just <$> translateToAxiom def
    PrimitiveDefn {} -> Just <$> translateToAxiom def
    DataOrRecSigDefn {} -> pure Nothing
    GeneralizableVar {} -> pure Nothing
    PrimitiveSortDefn {} -> pure Nothing

-- | Whether a definition can be represented as a library item.
isIndexableDefinition :: Definition -> Transl Bool
isIndexableDefinition def = case def.theDef of
  DataOrRecSigDefn {} -> pure False
  GeneralizableVar {} -> pure False
  PrimitiveSortDefn {} -> pure False
  _ -> not <$> isErasable def.defType

getKind :: Defn -> TS.DefKind
getKind = \case
  AbstractDefn defn -> getKind defn
  AxiomDefn {} -> TS.DKPostulate
  FunctionDefn {} -> TS.DKFunction
  DatatypeDefn {} -> TS.DKDatatype
  RecordDefn {} -> TS.DKRecord
  ConstructorDefn {} -> TS.DKConstructor
  PrimitiveDefn {} -> TS.DKPrimitive
  (DataOrRecSigDefn {}; GeneralizableVar {}; PrimitiveSortDefn {}) ->
    error "getKind: unsupported definition kind"

translateToAxiom :: Definition -> Transl TS.Definition
translateToAxiom def = do
  name <- translateQName def.defName
  let kind = getKind def.theDef
      (moduleName, position) = bindingSite def.defName
  signature <- translateType def.defType
  originalSignature <- withAllDefsOpaque $ translateType def.defType
  copyOf <- translateOrigin def
  pure $! constructDefinition Definition' {body = Nothing, ..}

translateFunDef :: Definition -> Transl TS.Definition
translateFunDef def = do
  name <- translateQName def.defName
  let (moduleName, position) = bindingSite def.defName
  signature <- translateType def.defType
  originalSignature <- withAllDefsOpaque $ translateType def.defType
  body <- ifM
    (isTransparentDef def.defName)
    do Just <$> translateTransparentDefBody def
    do pure Nothing
  copyOf <- translateOrigin def
  pure $! constructDefinition Definition' {kind = TS.DKFunction, ..}

-- | The definition that a copy was made from, following copies of copies. Agda
-- records it in the projection data of a record field, and otherwise in the
-- clause or constructor that the copy reduces to.
translateOrigin :: Definition -> Transl (Maybe TS.QName)
translateOrigin def
  | def.defCopy = do
      origin <- follow def.defName
      if origin == def.defName
        then pure Nothing
        else Just <$> translateQName origin
  | otherwise = pure Nothing
  where
    follow x = do
      info <- getConstInfo x
      case info.theDef of
        FunctionDefn FunctionData {_funProjection = Right p}
          | p.projOrig /= x -> follow p.projOrig
        _ ->
          reduceDefCopy x [] >>= \case
            YesReduction _ t | Just y <- headName t, y /= x -> follow y
            _ -> pure x
    headName = \case
      Lam _ b -> headName (unAbs b)
      Def y _ -> Just y
      Con c _ _ -> Just (conName c)
      _ -> Nothing

bindingSite :: QName -> (TS.ModuleName, Int)
bindingSite qname = (moduleName, position)
  where
    -- Since Agda 2.9 the implicit constructor of a record without a
    -- `constructor` directive has no binding site; use the record's instead.
    range =
      fromMaybe (impossible "bindingSite: no binding site")
        $ find (isJust . rangeModule)
        $ map nameBindingSite
        $ qnameName qname : reverse (mnameToList (qnameModule qname))
    moduleName = translateTopLevelModuleName $ fromJust $ rangeModule range
    -- Ref: Agda.Interaction.Highlighting.HTML.Base.annotate
    position = fromIntegral $ posPos $ fromJust $ rStart range

data Definition' = Definition'
  { name :: TS.QName,
    kind :: TS.DefKind,
    signature :: TS.Type,
    originalSignature :: TS.Type,
    body :: Maybe TS.Term,
    moduleName :: TS.ModuleName,
    position :: Int,
    copyOf :: Maybe TS.QName
  }

constructDefinition ::
  Definition' ->
  TS.Definition
constructDefinition Definition' {..} = TS.Definition {..}
  where
    -- FIXME: allFeature should also do normalisation instead not to forget.
    -- Features are not invariant under isomorphism!
    (sig, _) = TS.nfIso [] signature
    feature = TS.allFeature sig
