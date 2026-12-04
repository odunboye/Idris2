module Core.Normalise.Convert

import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Record
import Core.TT.Term
import Core.Transform
import Core.UnivSolver
import Core.Value

import Data.SortedMap

import Libraries.Data.NatSet
import Libraries.Data.List.SizeOf

%default covering

-- Row 42: Definitional proof irrelevance for squash-like types.
-- True if the constructor type has AT LEAST ONE Irrelevant-mode Pi binder
-- (`.(x : a)` dot-pattern notation) and NO Explicit Pi binders.
-- Implicit/AutoImplicit/DefImplicit binders are skipped.
-- This ensures plain unit types (e.g. `data Tag = MkTag`) are NOT treated
-- as proof-irrelevant — only genuine squash-like types are.
export
allExplicitErased : {vars : _} -> Term vars -> Bool
allExplicitErased tm = go False tm
  where
    go : Bool -> Term vars' -> Bool
    go found (Bind _ _ (Pi _ _ Implicit _) sc)        = go found sc
    go found (Bind _ _ (Pi _ _ AutoImplicit _) sc)    = go found sc
    go found (Bind _ _ (Pi _ _ (DefImplicit _) _) sc) = go found sc
    go found (Bind _ _ (Pi _ _ Irrelevant _) sc)      = go True sc
    go found (Bind _ _ (Pi _ _ Explicit _) _)          = False
    go found _                                          = found

-- True if the named data constructor is proof-irrelevant:
-- every explicit Pi binder in its type is erased (rig 0).
export
isProofIrrelevantCon : {auto c : Ref Ctxt Defs} -> Defs -> Name -> Core Bool
isProofIrrelevantCon defs nm
    = do Just gdef <- lookupCtxtExact nm (gamma defs)
             | Nothing => pure False
         pure (allExplicitErased (type gdef))

-- True if the named type constructor is proof-irrelevant: it has exactly
-- one data constructor and that constructor is proof-irrelevant.
export
isProofIrrelevantTyCon : {auto c : Ref Ctxt Defs} -> Defs -> Name -> Core Bool
isProofIrrelevantTyCon defs nm
    = do Just gdef <- lookupCtxtExact nm (gamma defs)
             | Nothing => pure False
         let TCon _ _ _ _ _ (Just [con]) _ = definition gdef
             | _ => pure False
         isProofIrrelevantCon defs con

data RewriteBudget : Type where

record ConversionState where
  constructor MkConversionState
  names : Ref QVar Int
  rewriteBudget : Ref RewriteBudget Nat

public export
interface Convert tm where
  convert : {auto c : Ref Ctxt Defs} ->
            {vars : Scope} ->
            Defs -> Env Term vars ->
            tm vars -> tm vars -> Core Bool
  convertInf : {auto c : Ref Ctxt Defs} ->
               {vars : Scope} ->
               Defs -> Env Term vars ->
               tm vars -> tm vars -> Core Bool

  convGen : {auto c : Ref Ctxt Defs} ->
            {vars : _} ->
            Ref QVar Int ->
            Bool -> -- skip forced arguments (must have checked the type
                    -- elsewhere first)
            Defs -> Env Term vars ->
            tm vars -> tm vars -> Core Bool

  convert defs env tm tm'
      = do q <- newRef QVar 0
           convGen q False defs env tm tm'

  convertInf defs env tm tm'
      = do q <- newRef QVar 0
           convGen q True defs env tm tm'

tryUpdate : {vars, vars' : _} ->
            List (Var vars, Var vars') ->
            Term vars -> Maybe (Term vars')
tryUpdate ms (Local fc l idx p)
    = do MkVar p' <- findIdx ms (MkVar p)
         pure $ Local fc l _ p'
  where
    findIdx : List (Var vars, Var vars') -> Var vars -> Maybe (Var vars')
    findIdx [] _ = Nothing
    findIdx ((old, v) :: ps) n
        = if old == n then Just v else findIdx ps n
tryUpdate ms (Ref fc nt n) = pure $ Ref fc nt n
tryUpdate ms (Meta fc n i args) = pure $ Meta fc n i !(traverse (tryUpdate ms) args)
tryUpdate ms (Bind fc x b sc)
    = do b' <- tryUpdateB b
         pure $ Bind fc x b' !(tryUpdate (map weakenP ms) sc)
  where
    tryUpdatePi : PiInfo (Term vars) -> Maybe (PiInfo (Term vars'))
    tryUpdatePi Explicit = pure Explicit
    tryUpdatePi Implicit = pure Implicit
    tryUpdatePi AutoImplicit = pure AutoImplicit
    tryUpdatePi (DefImplicit t) = pure $ DefImplicit !(tryUpdate ms t)
    tryUpdatePi Irrelevant = pure Irrelevant

    tryUpdateB : Binder (Term vars) -> Maybe (Binder (Term vars'))
    tryUpdateB (Lam fc r p t) = pure $ Lam fc r !(tryUpdatePi p) !(tryUpdate ms t)
    tryUpdateB (Let fc r v t) = pure $ Let fc r !(tryUpdate ms v) !(tryUpdate ms t)
    tryUpdateB (Pi fc r p t) = pure $ Pi fc r !(tryUpdatePi p) !(tryUpdate ms t)
    tryUpdateB _ = Nothing

    weakenP : {n : _} -> (Var vars, Var vars') ->
              (Var (n :: vars), Var (n :: vars'))
    weakenP (v, vs) = (weaken v, weaken vs)
tryUpdate ms (App fc f a) = pure $ App fc !(tryUpdate ms f) !(tryUpdate ms a)
tryUpdate ms (As fc s a p) = pure $ As fc s !(tryUpdate ms a) !(tryUpdate ms p)
tryUpdate ms (TDelayed fc r tm) = pure $ TDelayed fc r !(tryUpdate ms tm)
tryUpdate ms (TDelay fc r ty tm) = pure $ TDelay fc r !(tryUpdate ms ty) !(tryUpdate ms tm)
tryUpdate ms (TForce fc r tm) = pure $ TForce fc r !(tryUpdate ms tm)
tryUpdate ms (PrimVal fc c) = pure $ PrimVal fc c
tryUpdate ms (Erased fc a) = Erased fc <$> traverse (tryUpdate ms) a
tryUpdate ms (TType fc u) = pure $ TType fc u
tryUpdate ms (TFix fc c b) = pure $ TFix fc !(tryUpdate ms c) !(tryUpdate ms b)
tryUpdate ms (TLater fc c t) = pure $ TLater fc !(tryUpdate ms c) !(tryUpdate ms t)
tryUpdate ms (TNext fc c v) = pure $ TNext fc !(tryUpdate ms c) !(tryUpdate ms v)
tryUpdate ms (TTickAbs fc v b) = pure $ TTickAbs fc !(tryUpdate ms v) !(tryUpdate ms b)
tryUpdate ms (TTickApp fc fn a) = pure $ TTickApp fc !(tryUpdate ms fn) !(tryUpdate ms a)

mutual
  allConvNF : {auto c : Ref Ctxt Defs} ->
              {vars : _} ->
              ConversionState -> Bool -> Defs -> Env Term vars ->
              List (NF vars) -> List (NF vars) -> Core Bool
  allConvNF q i defs env [] [] = pure True
  allConvNF q i defs env (x :: xs) (y :: ys)
      = do ok <- allConvNF q i defs env xs ys
           if ok then convNF q i defs env x y
                 else pure False
  allConvNF q i defs env _ _ = pure False

  -- return False if anything differs at the head, to quickly find
  -- conversion failures without going deeply into all the arguments.
  -- True means they might still match
  quickConv : List (NF vars) -> List (NF vars) -> Bool
  quickConv [] [] = True
  quickConv (x :: xs) (y :: ys) = quickConvArg x y && quickConv xs ys
    where
      quickConvHead : NHead vars -> NHead vars -> Bool
      quickConvHead (NLocal {}) (NLocal {}) = True
      quickConvHead (NRef _ n) (NRef _ n') = n == n'
      quickConvHead (NMeta n _ _) (NMeta n' _ _) = n == n'
      quickConvHead _ _ = False

      quickConvArg : NF vars -> NF vars -> Bool
      quickConvArg (NBind {}) _ = True -- let's not worry about eta here...
      quickConvArg _ (NBind {}) = True
      quickConvArg (NApp _ h _) (NApp _ h' _) = quickConvHead h h'
      quickConvArg (NDCon _ _ t _ _) (NDCon _ _ t' _ _) = t == t'
      quickConvArg (NTCon _ n _ _) (NTCon _ n' _ _) = n == n'
      quickConvArg (NAs _ _ _ t) (NAs _ _ _ t') = quickConvArg t t'
      quickConvArg (NDelayed _ _ t) (NDelayed _ _ t') = quickConvArg t t'
      quickConvArg (NDelay {}) (NDelay {}) = True
      quickConvArg (NForce _ _ t _) (NForce _ _ t' _) = quickConvArg t t'
      quickConvArg (NPrimVal _ c) (NPrimVal _ c') = c == c'
      quickConvArg (NType {}) (NType {}) = True
      quickConvArg (NErased {}) _ = True
      quickConvArg _ (NErased {}) = True
      quickConvArg _ _ = False
  quickConv _ _ = False

  allConv : {auto c : Ref Ctxt Defs} ->
            {vars : _} ->
            ConversionState -> Bool -> Defs -> Env Term vars ->
            List (Closure vars) -> List (Closure vars) -> Core Bool
  allConv q i defs env xs ys
      = do xsnf <- traverse (evalClosure defs) xs
           ysnf <- traverse (evalClosure defs) ys
           if quickConv xsnf ysnf
              then allConvNF q i defs env xsnf ysnf
              else pure False

  -- If the case trees match in structure, get the list of variables which
  -- have to match in the call
  getMatchingVarAlt : {auto c : Ref Ctxt Defs} ->
                      {args, args' : _} ->
                      ConversionState -> Defs ->
                      List (Var args, Var args') ->
                      CaseAlt args -> CaseAlt args' ->
                      Core (Maybe (List (Var args, Var args')))
  getMatchingVarAlt q defs ms (ConCase n tag cargs t) (ConCase n' tag' cargs' t')
      = if n == n'
           then do let Just ms' = extend cargs cargs' ms
                        | Nothing => pure Nothing
                   Just ms <- getMatchingVars q defs ms' t t'
                        | Nothing => pure Nothing
                   -- drop the prefix from cargs/cargs' since they won't
                   -- be in the caller
                   pure (Just (mapMaybe (dropP (mkSizeOf cargs) (mkSizeOf cargs')) ms))
           else pure Nothing
    where
      weakenP : {0 c, c' : _} -> {0 args, args' : Scope} ->
                (Var args, Var args') ->
                (Var (c :: args), Var (c' :: args'))
      weakenP (v, vs) = (weaken v, weaken vs)

      extend : (cs : List Name) -> (cs' : List Name) ->
               (List (Var args, Var args')) ->
               Maybe (List (Var (cs ++ args), Var (cs' ++ args')))
      extend [] [] ms = pure ms
      extend (c :: cs) (c' :: cs') ms
          = do rest <- extend cs cs' ms
               pure ((first, first) :: map weakenP rest)
      extend _ _ _ = Nothing

      dropP : SizeOf cs -> SizeOf cs' ->
              (Var (cs ++ args), Var (cs' ++ args')) ->
              Maybe (Var args, Var args')
      dropP cs cs' (x, y) = pure (!(strengthenNs cs x), !(strengthenNs cs' y))

  getMatchingVarAlt q defs ms (ConstCase c t) (ConstCase c' t')
      = if c == c'
           then getMatchingVars q defs ms t t'
           else pure Nothing
  getMatchingVarAlt q defs ms (DefaultCase t) (DefaultCase t')
      = getMatchingVars q defs ms t t'
  getMatchingVarAlt _ _ _ _ _ = pure Nothing

  getMatchingVarAlts : {auto c : Ref Ctxt Defs} ->
                       {args, args' : _} ->
                       ConversionState -> Defs ->
                       List (Var args, Var args') ->
                       List (CaseAlt args) -> List (CaseAlt args') ->
                       Core (Maybe (List (Var args, Var args')))
  getMatchingVarAlts q defs ms [] [] = pure (Just ms)
  getMatchingVarAlts q defs ms (a :: as) (a' :: as')
      = do Just ms <- getMatchingVarAlt q defs ms a a'
                | Nothing => pure Nothing
           getMatchingVarAlts q defs ms as as'
  getMatchingVarAlts _ _ _ _ _ = pure Nothing

  getMatchingVars : {auto c : Ref Ctxt Defs} ->
                    {args, args' : _} ->
                    ConversionState -> Defs ->
                    List (Var args, Var args') ->
                    CaseTree args -> CaseTree args' ->
                    Core (Maybe (List (Var args, Var args')))
  getMatchingVars q defs ms (Case _ p _ alts) (Case _ p' _ alts')
      = getMatchingVarAlts q defs ((MkVar p, MkVar p') :: ms) alts alts'
  getMatchingVars q defs ms (STerm i tm) (STerm i' tm')
      = do let Just tm'' = tryUpdate ms tm
               | Nothing => pure Nothing
           let env = mkEnv (getLoc tm) args'
           if !(convNF q False defs env !(nf defs env tm'') !(nf defs env tm'))
              then pure (Just ms)
              else pure Nothing
  getMatchingVars q defs ms (Unmatched _) (Unmatched _) = pure (Just ms)
  getMatchingVars q defs ms Impossible Impossible = pure (Just ms)
  getMatchingVars _ _ _ _ _ = pure Nothing

  chkSameDefs : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                ConversionState -> Bool -> Defs -> Env Term vars ->
                Name -> Name ->
                List (Closure vars) -> List (Closure vars) -> Core Bool
  chkSameDefs q i defs env n n' nargs nargs'
     = do Just (PMDef _ args ct rt _) <- lookupDefExact n (gamma defs)
               | _ => pure False
          Just (PMDef _ args' ct' rt' _) <- lookupDefExact n' (gamma defs)
               | _ => pure False

          -- If the two case blocks match in structure, get which variables
          -- correspond. If corresponding variables convert, the two case
          -- blocks convert.
          Just ms <- getMatchingVars q defs [] ct ct'
               | Nothing => pure False
          convertMatches ms
     where
       -- We've only got the index into the argument list, and the indices
       -- don't match up, which is annoying. But it'll always be there!
       getArgPos : Nat -> List (Closure vars) -> Maybe (Closure vars)
       getArgPos _ [] = Nothing
       getArgPos Z (c :: cs) = pure c
       getArgPos (S k) (c :: cs) = getArgPos k cs

       convertMatches : {vs, vs' : _} ->
                        List (Var vs, Var vs') ->
                        Core Bool
       convertMatches [] = pure True
       convertMatches ((MkVar {varIdx = ix} p, MkVar {varIdx = iy} p') :: vs)
          = do let Just varg = getArgPos ix nargs
                   | Nothing => pure False
               let Just varg' = getArgPos iy nargs'
                   | Nothing => pure False
               pure $ !(convClosure q i defs env varg varg') &&
                      !(convertMatches vs)

  -- If two names are standing for case blocks, check the blocks originate
  -- from the same place, and have the same scrutinee
  chkConvCaseBlock : {auto c : Ref Ctxt Defs} ->
                     {vars : _} ->
                     FC -> ConversionState -> Bool -> Defs -> Env Term vars ->
                     NHead vars -> List (Closure vars) ->
                     NHead vars -> List (Closure vars) -> Core Bool
  chkConvCaseBlock fc q i defs env (NRef _ n) nargs (NRef _ n') nargs'
      = do NS _ (CaseBlock {}) <- full (gamma defs) n
              | _ => pure False
           NS _ (CaseBlock {}) <- full (gamma defs) n'
              | _ => pure False
           False <- chkSameDefs q i defs env n n' nargs nargs'
              | True => pure True
           -- both case operators. Due to the way they're elaborated, two
           -- blocks might arise from the same source but have different
           -- names. So we consider them the same if the scrutinees convert,
           -- and the functions are defined at the same location. This is a
           -- bit of a hack - and relies on the location being stored in the
           -- term accurately - but otherwise it's a quick way to find out!
           Just def <- lookupCtxtExact n (gamma defs)
                | _ => pure False
           Just def' <- lookupCtxtExact n' (gamma defs)
                | _ => pure False
           let PMDef _ _ tree _ _ = definition def
                | _ => pure False
           let PMDef _ _ tree' _ _ = definition def'
                | _ => pure False
           let Just scpos = findArgPos tree
                | Nothing => pure False
           let Just scpos' = findArgPos tree'
                | Nothing => pure False
           let Just sc = getScrutinee scpos nargs
                | Nothing => pure False
           let Just sc' = getScrutinee scpos' nargs'
                | Nothing => pure False
           ignore $ convClosure q i defs env sc sc'
           pure (location def == location def')
    where
      -- Need to find the position of the scrutinee to see if they are the
      -- same
      findArgPos : CaseTree as -> Maybe Nat
      findArgPos (Case idx p _ _) = Just idx
      findArgPos _ = Nothing

      getScrutinee : Nat -> List (Closure vs) -> Maybe (Closure vs)
      getScrutinee Z (x :: xs) = Just x
      getScrutinee (S k) (x :: xs) = getScrutinee k xs
      getScrutinee _ _ = Nothing
  chkConvCaseBlock _ _ _ _ _ _ _ _ _ = pure False

  chkConvHead : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                ConversionState -> Bool -> Defs -> Env Term vars ->
                NHead vars -> NHead vars -> Core Bool
  chkConvHead q i defs env (NLocal _ idx _) (NLocal _ idx' _) = pure $ idx == idx'
  chkConvHead q i defs env (NRef _ n) (NRef _ n') = pure $ n == n'
  chkConvHead q inf defs env (NMeta n i args) (NMeta n' i' args')
     = if i == i'
          then allConv q inf defs env args args'
          else pure False
  chkConvHead q i defs env _ _ = pure False

  convPiInfo : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               ConversionState -> Bool -> Defs -> Env Term vars ->
               PiInfo (Closure vars) -> PiInfo (Closure vars) -> Core Bool
  convPiInfo q i defs env Implicit Implicit = pure True
  convPiInfo q i defs env Explicit Explicit = pure True
  convPiInfo q i defs env AutoImplicit AutoImplicit = pure True
  convPiInfo q i defs env (DefImplicit x) (DefImplicit y) = convClosure q i defs env x y
  convPiInfo q i defs env Irrelevant Irrelevant = pure True
  convPiInfo q i defs env _ _ = pure False

  convBinders : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                ConversionState -> Bool -> Defs -> Env Term vars ->
                Binder (Closure vars) -> Binder (Closure vars) -> Core Bool
  convBinders q i defs env bx by
    = if sameBinders bx by && multiplicity bx == multiplicity by
         then allM id [ convPiInfo q i defs env (piInfo bx) (piInfo by)
                      , convClosure q i defs env (binderType bx) (binderType by)]
         else pure False
    where
      sameBinders : Binder (Closure vars) -> Binder (Closure vars) -> Bool
      sameBinders (Pi {}) (Pi {}) = True
      sameBinders (Lam {}) (Lam {}) = True
      sameBinders _ _ = False

  -- True if an NF is an unsolved metavariable application — used to guard
  -- record η-equality so we don't η-expand into holes.
  isMeta : NF vars -> Bool
  isMeta (NApp _ (NMeta _ _ _) _) = True
  isMeta _ = False

  -- η-equality for single-constructor record types.
  --
  -- If one side is a fully-applied data constructor `NDCon nm tag arity args`
  -- and the other is a neutral term whose *type* is the matching record type,
  -- expand the neutral term into a constructor form by applying all of the
  -- record's field projectors.  Then compare field-by-field.
  --
  -- This lets the kernel accept, e.g.:
  --   p : Point     ──   MkPoint p.x p.y  ≡  p
  -- without requiring the programmer to η-expand manually.
  tryRecordEta : {auto c : Ref Ctxt Defs} -> {vars : _} ->
                 ConversionState -> Bool -> Defs -> Env Term vars ->
                 Name -> Int -> Nat -> List (FC, Closure vars) -> NF vars ->
                 Core Bool
  tryRecordEta q i defs env nm tag arity args neutral
      = do -- Never η-expand a metavariable: it hasn't been solved yet.
           let False = isMeta neutral | _ => pure False
           -- Use the full context (defs may have been cleared for quoting).
           fullDefs <- get Ctxt
           -- Arity must match the argument list length.
           let True = length args == arity | _ => pure False
           Just gdef <- lookupCtxtExact nm (gamma fullDefs) | _ => pure False
           -- The constructor's return type must name a record type.
           let Just tyName = returnTyCon (type gdef) | _ => pure False
           Just tyDef <- lookupCtxtExact tyName (gamma fullDefs) | _ => pure False
           -- That record type must have exactly one constructor (it's a record).
           let TCon _ _ _ _ _ (Just [_]) _ = definition tyDef | _ => pure False
           -- Collect the projector names for each field, in order.
           let pns   = projectorNS (fullname tyDef)
           let projs = getConProjectors pns (type gdef)
           let True  = length projs == length args | _ => pure False
           -- Quote the neutral term and any erased (type-parameter) args so we
           -- can build the projector applications as raw Terms.
           empty <- clearDefs fullDefs
           neutralTm <- quote empty env neutral
           let projsAndArgCls = zip projs (map Builtin.snd args)
           -- Erased args are those whose projector slot is Nothing.
           erasedTms <- traverse
               (\cl => do v <- evalClosureWithOpts fullDefs defaultOpts cl
                          quote empty env v)
               (mapMaybe (\(mp, cl) => case mp of Nothing => Just cl; _ => Nothing)
                         projsAndArgCls)
           -- For each field, build `proj erasedArgs... neutralTm` and normalise.
           etaNFsAndFound <- for projsAndArgCls $ \(mproj, _) =>
             case mproj of
               Nothing => pure (NErased EmptyFC Placeholder, False)
               Just proj =>
                 case !(lookupCtxtExactI proj (gamma fullDefs)) of
                   Nothing => pure (NErased EmptyFC Placeholder, False)
                   Just (idx, _) => do
                     let base        = Ref EmptyFC Func (Resolved idx)
                     let withTyArgs  = foldl (\acc, tm => App EmptyFC acc tm) base erasedTms
                     etaNF <- nf fullDefs env (App EmptyFC withTyArgs neutralTm)
                     pure (etaNF, True)
           -- Require at least one real projector (or zero fields — unit record).
           let True = null projs || any (\x => Builtin.snd x) etaNFsAndFound
                    | _ => pure False
           -- Compare each constructor argument against its projected form.
           argNFs <- traverse (evalClosureWithOpts fullDefs defaultOpts) (map snd args)
           allM (\(argNF, etaNF) => convNF q i fullDefs env argNF etaNF)
                (zip argNFs (map fst etaNFsAndFound))

  -- Both fallbacks share the allowance of the enclosing conversion.
  retryRewrite : {auto c : Ref Ctxt Defs} ->
                 {vars : _} ->
                 ConversionState -> Bool -> Defs -> Env Term vars ->
                 NF vars -> NF vars -> Core Bool
  retryRewrite q i defs env x y
      = do empty <- clearDefs defs
           xtm <- quote empty env x
           ytm <- quote empty env y
           xtm' <- applyDefinitionalRewrites spend env xtm
           ytm' <- applyDefinitionalRewrites spend env ytm
           if eqTerm xtm xtm' && eqTerm ytm ytm'
              then pure False
              else do fullDefs <- get Ctxt
                      convNF q i fullDefs env
                          !(nf fullDefs env xtm') !(nf fullDefs env ytm')
    where
      spend : FC -> Name -> Core ()
      spend fc rule = case !(get RewriteBudget @{rewriteBudget q}) of
        Z => do name <- toFullNames rule
                throw (GenericMsg fc
                  ("Definitional rewrite budget exhausted during type conversion at rule " ++ show name))
        S remaining => put RewriteBudget remaining @{rewriteBudget q}

  convClosure : {auto c : Ref Ctxt Defs} -> {vars : _} ->
                ConversionState -> Bool -> Defs -> Env Term vars ->
                Closure vars -> Closure vars -> Core Bool
  convClosure q i defs env x y =
    convNF q i defs env !(evalClosure defs x) !(evalClosure defs y)

  convNF : {auto c : Ref Ctxt Defs} -> {vars : _} ->
           ConversionState -> Bool -> Defs -> Env Term vars ->
           NF vars -> NF vars -> Core Bool
  -- η-equality for single-constructor record types.
  -- Try these cases early so that `NDCon nm .. ≡ neutralOfSameType` works
  -- before falling through to the structural NDCon check below.
  convNF q i defs env (NDCon _ nm tag arity args) tmy@(NApp _ _ _)
      = tryRecordEta q i defs env nm tag arity args tmy
  convNF q i defs env tmx@(NApp _ _ _) (NDCon _ nm tag arity args)
      = tryRecordEta q i defs env nm tag arity args tmx

  convNF q i defs env (NBind fc x b sc) (NBind _ x' b' sc')
      = do var <- genName "conv" @{names q}
           let c = MkClosure defaultOpts LocalEnv.empty env (Ref fc Bound var)
           bok <- convBinders q i defs env b b'
           if bok
              then do bsc <- sc defs c
                      bsc' <- sc' defs c
                      levelParam <- if x == x' then pure False
                                      else levelTypeNF !(evalClosure defs (binderType b))
                      if levelParam
                         then do empty <- clearDefs defs
                                 left <- quote empty env bsc
                                 right <- quote empty env bsc'
                                 let left = substUnivVarsInTerm (singleton x (UVar var)) left
                                 let right = substUnivVarsInTerm (singleton x' (UVar var)) right
                                 convNF q i defs env !(nf defs env left) !(nf defs env right)
                         else convNF q i defs env bsc bsc'
              else pure False

  convNF q i defs env tmx@(NBind fc x (Lam fc' c ix tx) scx) tmy
      = do empty <- clearDefs defs
           etay <- nf defs env
                      (Bind fc x (Lam fc' c !(traverse (quote empty env) ix) !(quote empty env tx))
                         (App fc (weaken !(quote empty env tmy))
                              (Local fc Nothing _ First)))
           convNF q i defs env tmx etay
  convNF q i defs env tmx tmy@(NBind fc y (Lam fc' c iy ty) scy)
      = do empty <- clearDefs defs
           etax <- nf defs env
                      (Bind fc y (Lam fc' c !(traverse (quote empty env) iy) !(quote empty env ty))
                         (App fc (weaken !(quote empty env tmx))
                              (Local fc Nothing _ First)))
           convNF q i defs env etax tmy

  convNF q inf defs env (NApp fc val args) (NApp _ val' args')
      = if !(chkConvHead q inf defs env val val')
           then do i <- getInfPos val
                   allConv q inf defs env (drop i args1) (drop i args2)
           else do blockConv <- chkConvCaseBlock fc q inf defs env val args1 val' args2
                   if blockConv
                      then pure True
                      else do r <- retryRewrite q inf defs env
                                      (NApp fc val args) (NApp fc val' args')
                              if r then pure True
                                   else do mty <- headTyConName val
                                           case mty of
                                             Just nm => isProofIrrelevantTyCon defs nm
                                             Nothing => pure False
      where
        getInfPos : NHead vars -> Core NatSet
        getInfPos (NRef _ n)
            = if inf
                 then do Just gdef <- lookupCtxtExact n (gamma defs)
                              | _ => pure NatSet.empty
                         pure (inferrable gdef)
                 else pure NatSet.empty
        getInfPos _ = pure NatSet.empty

        -- Discard file context information irrelevant for conversion checking
        args1 : List (Closure vars)
        args1 = map snd args

        args2 : List (Closure vars)
        args2 = map snd args'

        -- For a local-variable head, look up its type from the environment
        -- and return the outermost type constructor name (if any).
        -- This enables type-directed proof irrelevance: two neutral terms of
        -- the same proof-irrelevant type are definitionally equal (Row 42).
        headTyConName : NHead vars -> Core (Maybe Name)
        headTyConName (NLocal _ _ p)
            = do let ty = binderType (getBinder p env)
                 tyNF <- nf defs env ty
                 case tyNF of
                   NTCon _ nm _ _ => pure (Just nm)
                   _ => pure Nothing
        headTyConName _ = pure Nothing

  convNF q i defs env (NDCon _ nm tag _ args) (NDCon _ nm' tag' _ args')
      = if tag == tag'
           then if !(isProofIrrelevantCon defs nm)
                   then pure True   -- Row 42: definitional proof irrelevance
                   else allConv q i defs env (map snd args) (map snd args')
           else pure False
  convNF q i defs env (NTCon _ nm _ args) (NTCon _ nm' _ args')
      = if nm == nm'
           then allConv q i defs env (map snd args) (map snd args')
           else pure False
  convNF q i defs env (NAs _ _ _ tm) (NAs _ _ _ tm')
      = convNF q i defs env tm tm'

  convNF q i defs env (NDelayed _ r arg) (NDelayed _ r' arg')
      = if compatible r r'
           then convNF q i defs env arg arg'
           else pure False
  convNF q i defs env (NDelay _ r _ arg) (NDelay _ r' _ arg')
      = if compatible r r'
           then do -- if it's codata, don't reduce the argument or we might
                   -- go for ever, if it's infinite
                   adefs <- case r of
                                 LLazy => pure defs
                                 _ => clearDefs defs
                   convClosure q i adefs env arg arg'
           else pure False
  convNF q i defs env (NForce _ r arg args) (NForce _ r' arg' args')
      = if compatible r r'
           then if !(convNF q i defs env arg arg')
                   then allConv q i defs env (map snd args) (map snd args')
                   else pure False
           else pure False

  convNF q i defs env (NPrimVal _ c) (NPrimVal _ c') = pure (c == c')
  convNF q i defs env (NErased _ (Dotted t)) u = convNF q i defs env t u
  convNF q i defs env t (NErased _ (Dotted u)) = convNF q i defs env t u
  convNF q i defs env (NErased {}) _ = pure True
  convNF q i defs env _ (NErased {}) = pure True
  convNF q i defs env (NType _ ul) (NType _ ur)
      = -- Conversion is definitional equality. Cumulativity is a
        -- directed check between a term's type and its expected type.
        let l = normaliseLevel ul
            r = normaliseLevel ur in
        -- Some callers compare declarations before their inferred
        -- levels have been solved. Only reject known inequalities here.
        pure (leqUnivLevel l r /= Just False && leqUnivLevel r l /= Just False)
  convNF q i defs env x y = retryRewrite q i defs env x y

  export
  Convert NF where
    convGen q i defs env x y
        = do budget <- newRef RewriteBudget 128
             convNF (MkConversionState q budget) i defs env x y

  export
  Convert Term where
    convGen q i defs env x y
        = convGen q i defs env !(nf defs env x) !(nf defs env y)

  export
  Convert Closure where
    convGen q i defs env x y
        = convGen q i defs env !(evalClosure defs x) !(evalClosure defs y)
