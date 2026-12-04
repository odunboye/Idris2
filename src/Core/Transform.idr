module Core.Transform

import Core.Context
import Core.Env
import Core.RewriteCheck

import Data.List

import Libraries.Data.NameMap

%default total

ruleError : FC -> Name -> String -> Core a
ruleError fc name reason =
  throw (GenericMsg fc ("Checked rewrite " ++ show name ++ ": " ++ reason))

isChecked : Transform -> Bool
isChecked (MkTransform CheckedRewrite _ _ _ _) = True
isChecked _ = False

isDefinitional : Transform -> Bool
isDefinitional (MkTransform CodegenTransform _ _ _ _) = False
isDefinitional _ = True

covering
convertRule : {auto c : Ref Ctxt Defs} ->
              FC -> Name -> Term vars -> Term vars -> Core AlgebraicRule
convertRule fc name lhs rhs = do
  Just left <- pure (algebraicTerm !(toFullNames lhs))
    | Nothing => ruleError fc name "expected a first-order left-hand side"
  Just right <- pure (algebraicTerm !(toFullNames rhs))
    | Nothing => ruleError fc name "expected a first-order right-hand side"
  let rule = MkAlgebraicRule name left right
  case checkRule rule of
    Nothing => pure rule
    Just reason => ruleError fc name reason

covering
ordinaryRules : {auto c : Ref Ctxt Defs} ->
                FC -> List Name -> List Name -> Core (List Name, List AlgebraicRule)
ordinaryRules fc seen [] = pure (seen, [])
ordinaryRules fc seen (name :: rest) =
  if name `elem` seen then ordinaryRules fc seen rest else do
    defs <- get Ctxt
    Just def <- lookupCtxtExact name (gamma defs)
      | Nothing => ruleError fc name "ordinary definition unavailable for checking"
    rules <- case definition def of
      DCon {} => pure []
      TCon {} => pure []
      ExternDef {} => pure []
      ForeignDef {} => pure []
      PMDef _ _ _ _ (first :: others) =>
        traverse (\(_ ** (_, lhs, rhs)) => convertRule fc name lhs rhs) (first :: others)
      _ => ruleError fc name "ordinary reduction is outside the checked fragment"
    let referenced = concatMap (\rule => symbols rule.left ++ symbols rule.right) rules
    (heads, later) <- ordinaryRules fc (name :: seen) (referenced ++ rest)
    pure (heads, rules ++ later)

covering
convertCheckedRule : {auto c : Ref Ctxt Defs} -> FC -> Transform -> Core AlgebraicRule
convertCheckedRule fc (MkTransform {vars} _ name _ lhs rhs) = do
  fullName <- toFullNames name
  let App {} = lhs
      | _ => ruleError fc fullName "expected a function application on the left"
  let Ref _ Func _ = getFn lhs
      | _ => ruleError fc fullName "expected a named function on the left"
  rule <- convertRule fc fullName lhs rhs
  if matchesAllArguments (length vars) rule.left
     then pure rule
     else ruleError fc fullName "every lemma argument must be matched on the left"

covering
validateRules : {auto c : Ref Ctxt Defs} -> FC -> List Transform -> Core ()
validateRules fc transforms =
  case filter isChecked transforms of
    [] => pure ()
    checked => do
      rules <- traverse (convertCheckedRule fc) checked
      let referenced = concatMap (\rule => symbols rule.left ++ symbols rule.right) rules
      (heads, ordinary) <- ordinaryRules fc [] referenced
      traverse_ (checkUnchecked heads) (filter (not . isChecked) transforms)
      case firstUnjoined (rules ++ ordinary) of
        Nothing => pure ()
        Just (outer, inner) =>
          ruleError fc outer ("cannot join overlap with " ++ show inner)
  where
    checkUnchecked : List Name -> Transform -> Core ()
    checkUnchecked heads transform =
      case getFnName transform of
        Nothing => pure ()
        Just head => when (!(toFullNames head) `elem` heads) $
          ruleError fc !(toFullNames head) "unchecked transform on a checked symbol"

covering
activeTransforms : {auto c : Ref Ctxt Defs} -> Core (List Transform)
activeTransforms = do
  resolveTransforms
  defs <- get Ctxt
  pure (concat (values (transforms defs)))

export
covering
checkTransformRegistration : {auto c : Ref Ctxt Defs} -> FC -> Transform -> Core ()
checkTransformRegistration fc rule = validateRules fc (rule :: !activeTransforms)

export
covering
checkImportedTransforms : {auto c : Ref Ctxt Defs} -> FC -> Core ()
checkImportedTransforms fc = do
  defs <- get Ctxt
  when (any (isChecked . snd) (pendingTransforms defs) ||
        any (any isChecked) (values (transforms defs))) $
    validateRules fc !activeTransforms

unload : List (FC, Term vars) -> Term vars -> Term vars
unload [] fn = fn
unload ((fc, arg) :: args) fn = unload args (App fc fn arg)

-- List of matches on LHS
data MatchVars : Scope -> Scope -> Type where
     None : MatchVars lhsvars vs
     Match : (idx : Nat) -> (0 p : IsVar n idx lhsvars) -> Term vs ->
             MatchVars lhsvars vs -> MatchVars lhsvars vs

lookupMatch : (idx : Nat) -> (0 p : IsVar n idx lhsvars) -> MatchVars lhsvars vs ->
              Maybe (Term vs)
lookupMatch idx p None = Nothing
lookupMatch idx p (Match v _ val rest)
    = if idx == v
         then Just val
         else lookupMatch idx p rest

addMatch : (idx : Nat) -> (0 p : IsVar n idx lhsvars) -> Term vs ->
           MatchVars lhsvars vs -> Maybe (MatchVars lhsvars vs)
addMatch idx p val ms
    = case lookupMatch idx p ms of
           Nothing => Just (Match idx p val ms)
           Just val' => if eqTerm val val'
                           then Just ms
                           else Nothing

-- LHS of a rule must be a function application, so there's not much work
-- to do here!
match : MatchVars vars vs ->
        Term vars -> Term vs -> Maybe (MatchVars vars vs)
match ms (Local _ _ idx p) val
    = addMatch idx p val ms
match ms (App _ f a) (App _ f' a')
    = do ms' <- match ms f f'
         match ms' a a'
match ms x y
    = if eqTerm x y
         then Just ms
         else Nothing

covering
tryReplace : MatchVars vars vs -> Term vars -> Maybe (Term vs)
tryReplace ms (Local _ _ idx p) = lookupMatch idx p ms
tryReplace ms (Ref fc nt n) = pure (Ref fc nt n)
tryReplace ms (Meta fc n i as)
    = do as' <- traverse (tryReplace ms) as
         pure (Meta fc n i as')
tryReplace ms (Bind fc x b sc)
    = Nothing -- TODO: can't do this yet... need to be able to weaken ms
              -- Rules are unlikely to have binders usually but we should
              -- still support it eventually
tryReplace ms (App fc f a)
    = do f' <- tryReplace ms f
         a' <- tryReplace ms a
         pure (App fc f' a')
tryReplace ms (As fc s a p)
    = do a' <- tryReplace ms a
         p' <- tryReplace ms p
         pure (As fc s a' p')
tryReplace ms (TDelayed fc r tm)
    = do tm' <- tryReplace ms tm
         pure (TDelayed fc r tm')
tryReplace ms (TDelay fc r ty tm)
    = do ty' <- tryReplace ms ty
         tm' <- tryReplace ms tm
         pure (TDelay fc r ty' tm')
tryReplace ms (TForce fc r tm)
    = do tm' <- tryReplace ms tm
         pure (TForce fc r tm')
tryReplace ms (PrimVal fc c) = pure (PrimVal fc c)
tryReplace ms (Erased fc Impossible) = pure (Erased fc Impossible)
tryReplace ms (Erased fc Placeholder) = pure (Erased fc Placeholder)
tryReplace ms (Erased fc (Dotted t)) = Erased fc . Dotted <$> tryReplace ms t
tryReplace ms (TType fc u) = pure (TType fc u)
tryReplace ms (TFix fc c b) = TFix fc <$> tryReplace ms c <*> tryReplace ms b
tryReplace ms (TLater fc c t) = TLater fc <$> tryReplace ms c <*> tryReplace ms t
tryReplace ms (TNext fc c v) = TNext fc <$> tryReplace ms c <*> tryReplace ms v
tryReplace ms (TTickAbs fc v b) = TTickAbs fc <$> tryReplace ms v <*> tryReplace ms b
tryReplace ms (TTickApp fc fn a) = TTickApp fc <$> tryReplace ms fn <*> tryReplace ms a

covering
tryApply : Transform -> Term vs -> Maybe (Term vs)
tryApply trans@(MkTransform {vars} _ n _ lhs rhs) tm
   = case match None lhs tm of
          Just ms => tryReplace ms rhs
          Nothing =>
            case tm of
                 App fc f a =>
                     do f' <- tryApply trans f
                        Just (App fc f' a)
                 _ => Nothing

covering
apply : List Transform -> Term vars -> Maybe (Name, Term vars)
apply [] tm = Nothing
apply (t@(MkTransform _ name _ _ _) :: ts) tm =
  case tryApply t tm of
    Nothing => apply ts tm
    Just result => Just (name, result)

data Upd : Type where

covering
trans : {auto c : Ref Ctxt Defs} ->
        {auto u : Ref Upd Bool} ->
        (Transform -> Bool) -> (FC -> Name -> Core ()) ->
        Env Term vars -> List (FC, Term vars) -> Term vars ->
        Core (Term vars)
trans allow note env stk (Ref fc Func fn)
    = do defs <- get Ctxt
         case lookup fn (transforms defs) of
              Nothing => pure (unload stk (Ref fc Func fn))
              Just ts =>
                let fullapp = unload stk (Ref fc Func fn) in
                case apply (filter allow ts) fullapp of
                  Nothing => pure fullapp
                  Just (name, rewritten) => do
                    note fc name
                    put Upd True
                    pure rewritten
trans allow note env stk (Meta fc n i args)
    = do args' <- traverse (trans allow note env []) args
         pure $ unload stk (Meta fc n i args')
trans allow note env stk (Bind fc x b sc)
    = do b' <- traverse (trans allow note env []) b
         sc' <- trans allow note (b' :: env) [] sc
         pure $ unload stk (Bind fc x b' sc')
trans allow note env stk (App fc fn arg)
    = do arg' <- trans allow note env [] arg
         trans allow note env ((fc, arg') :: stk) fn
trans allow note env stk (TDelayed fc r tm)
    = do tm' <- trans allow note env [] tm
         pure $ unload stk (TDelayed fc r tm')
trans allow note env stk (TDelay fc r ty tm)
    = do ty' <- trans allow note env [] ty
         tm' <- trans allow note env [] tm
         pure $ unload stk (TDelay fc r ty' tm')
trans allow note env stk (TForce fc r tm)
    = do tm' <- trans allow note env [] tm
         pure $ unload stk (TForce fc r tm')
trans allow note env stk tm = pure $ unload stk tm

covering
transLoop : {auto c : Ref Ctxt Defs} ->
            (Transform -> Bool) -> (FC -> Name -> Core ()) ->
            Nat -> Env Term vars -> Term vars -> Core (Term vars)
transLoop allow note Z env tm = pure tm
transLoop allow note (S k) env tm
    = do u <- newRef Upd False
         tm' <- trans allow note env [] tm
         upd <- get Upd
         if upd -- If there was a transform applied, go around again until
                -- we hit the threshold
            then transLoop allow note k env tm'
            else pure tm'

covering
applyTransformsWith : {auto c : Ref Ctxt Defs} ->
                      (Transform -> Bool) -> (FC -> Name -> Core ()) ->
                      Env Term vars -> Term vars -> Core (Term vars)
applyTransformsWith allow note env tm = do
  resolveTransforms
  transLoop allow note 5 env tm

export
covering
applyTransforms : {auto c : Ref Ctxt Defs} ->
                  Env Term vars -> Term vars -> Core (Term vars)
applyTransforms = applyTransformsWith (const True) (\_, _ => pure ())

export
covering
applyDefinitionalRewrites : {auto c : Ref Ctxt Defs} ->
                            (FC -> Name -> Core ()) -> Env Term vars ->
                            Term vars -> Core (Term vars)
applyDefinitionalRewrites = applyTransformsWith isDefinitional
