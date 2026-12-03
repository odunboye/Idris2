module Core.Transform

import Core.Context
import Core.Env

import Libraries.Data.NameMap

%default total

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
tryApply trans@(MkTransform {vars} n _ lhs rhs) tm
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
apply (t@(MkTransform name _ _ _) :: ts) tm =
  case tryApply t tm of
    Nothing => apply ts tm
    Just result => Just (name, result)

data Upd : Type where

covering
trans : {auto c : Ref Ctxt Defs} ->
        {auto u : Ref Upd Bool} ->
        (FC -> Name -> Core ()) -> Env Term vars -> List (FC, Term vars) -> Term vars ->
        Core (Term vars)
trans note env stk (Ref fc Func fn)
    = do defs <- get Ctxt
         case lookup fn (transforms defs) of
              Nothing => pure (unload stk (Ref fc Func fn))
              Just ts =>
                let fullapp = unload stk (Ref fc Func fn) in
                case apply ts fullapp of
                  Nothing => pure fullapp
                  Just (name, rewritten) => do
                    note fc name
                    put Upd True
                    pure rewritten
trans note env stk (Meta fc n i args)
    = do args' <- traverse (trans note env []) args
         pure $ unload stk (Meta fc n i args')
trans note env stk (Bind fc x b sc)
    = do b' <- traverse (trans note env []) b
         sc' <- trans note (b' :: env) [] sc
         pure $ unload stk (Bind fc x b' sc')
trans note env stk (App fc fn arg)
    = do arg' <- trans note env [] arg
         trans note env ((fc, arg') :: stk) fn
trans note env stk (TDelayed fc r tm)
    = do tm' <- trans note env [] tm
         pure $ unload stk (TDelayed fc r tm')
trans note env stk (TDelay fc r ty tm)
    = do ty' <- trans note env [] ty
         tm' <- trans note env [] tm
         pure $ unload stk (TDelay fc r ty' tm')
trans note env stk (TForce fc r tm)
    = do tm' <- trans note env [] tm
         pure $ unload stk (TForce fc r tm')
trans note env stk tm = pure $ unload stk tm

covering
transLoop : {auto c : Ref Ctxt Defs} ->
            (FC -> Name -> Core ()) -> Nat -> Env Term vars -> Term vars -> Core (Term vars)
transLoop note Z env tm = pure tm
transLoop note (S k) env tm
    = do u <- newRef Upd False
         tm' <- trans note env [] tm
         upd <- get Upd
         if upd -- If there was a transform applied, go around again until
                -- we hit the threshold
            then transLoop note k env tm'
            else pure tm'

export
covering
applyTransformsWith : {auto c : Ref Ctxt Defs} ->
                      (FC -> Name -> Core ()) -> Env Term vars ->
                      Term vars -> Core (Term vars)
applyTransformsWith note env tm = do
  resolveTransforms
  transLoop note 5 env tm

export
covering
applyTransforms : {auto c : Ref Ctxt Defs} ->
                  Env Term vars -> Term vars -> Core (Term vars)
applyTransforms = applyTransformsWith (\_, _ => pure ())
