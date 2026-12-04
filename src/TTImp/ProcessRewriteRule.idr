module TTImp.ProcessRewriteRule

-- %rewrite — promote an equality proof to a definitional rewrite rule.
--
-- Usage: %rewrite "lemmaName"
--
-- The lemma must have type of the form
--   (x1 : T1) -> ... -> (xn : Tn) -> lhs = rhs
-- After processing, every occurrence of `lhs` (with xi as pattern
-- variables) will be rewritten to `rhs` in the conversion fallback.

import Core.Case.CaseTree
import Core.Context
import Core.Context.Log
import Core.Core
import Core.Env
import Core.Hash
import Core.Normalise.Eval
import Core.Normalise.Quote
import Core.Termination
import Core.Transform
import Core.TT
import Core.Value

import Libraries.Data.NameMap

%default covering

-- Peel Pi binders off the front of a term, accumulating an Env.
-- Returns (vars' ** (env, body)) where env : Env Term vars'
-- and body : Term vars', with the Pi-bound names as de Bruijn locals.
peelPis : {vars : _} -> Env Term vars -> Term vars ->
          (vars' ** (Env Term vars', Term vars'))
peelPis env (Bind _ _ binder@(Pi _ _ _ _) sc) = peelPis (binder :: env) sc
peelPis env tm = (_ ** (env, tm))

-- Given a term in scope vars (after Pi-peeling), normalise it and check
-- whether it is an application of the equality type constructor.
-- If so, return (lhsTm, rhsTm) both in scope vars.
extractEqSides : {auto c : Ref Ctxt Defs} -> {vars : _} ->
                 Bool -> Defs -> Env Term vars -> Term vars ->
                 Core (Maybe (Term vars, Term vars))
extractEqSides checked defs env body
    = do nfBody <- nf defs env body
         case nfBody of
              NTCon _ eqName _ args =>
                do actual <- getFullName eqName
                   supported <- if checked
                                   then pure (actual == NS builtinNS (UN (Basic "Equal")))
                                   else isEqualTy eqName
                   True <- pure supported
                       | False => pure Nothing
                   let args = reverse (map snd args)
                   case args of
                        rhsVal :: lhsVal :: rest =>
                          do valid <- if checked then sameEndpointType rest else pure True
                             if valid
                                then do lhs <- quote defs env !(evalClosure defs lhsVal)
                                        rhs <- quote defs env !(evalClosure defs rhsVal)
                                        pure (Just (lhs, rhs))
                                else pure Nothing
                        _ => pure Nothing
              _ => pure Nothing
  where
    sameEndpointType : List (Closure vars) -> Core Bool
    sameEndpointType [rhsTy, lhsTy] = do
      leftType <- quote defs env !(evalClosure defs lhsTy)
      rightType <- quote defs env !(evalClosure defs rhsTy)
      pure (eqTerm leftType rightType)
    sameEndpointType _ = pure False

-- Totality can be computed while a referenced declaration or hole is
-- unresolved. A rule must have evidence available when it enters conversion.
proofIsDefined : {auto c : Ref Ctxt Defs} -> Defs -> Name -> Core Bool
proofIsDefined defs name = check empty [name]
  where
    check : NameMap () -> List Name -> Core Bool
    check seen [] = pure True
    check seen (n :: rest) = do
      resolved <- toResolvedNames n
      case lookup resolved seen of
        Just () => check seen rest
        Nothing => do
          Just def <- lookupCtxtExact resolved (gamma defs)
            | Nothing => pure False
          let visited = insert resolved () seen
          case definition def of
            None => pure False
            Hole {} => pure False
            BySearch {} => pure False
            Guess {} => pure False
            ImpBind => pure False
            Delayed => pure False
            PMDef _ _ tree _ _ =>
              check visited (keys (getMetas (type def)) ++
                             keys (CaseTree.addRefs (Resolved (-1)) (CaseTree.getMetas tree) tree) ++
                             rest)
            _ => check visited rest

||| Register an equality lemma as a definitional rewrite rule.
|||
||| Looks up `lemmaName` in the context, peels its Pi-telescope, extracts
||| the LHS and RHS of the innermost equality, and calls `addTransform`.
||| The LHS head function determines which transforms fire during
||| conversion checking (via `applyDefinitionalRewrites` in the Convert fallback).
export
processRewriteRule : {auto c : Ref Ctxt Defs} ->
                     FC -> Bool -> Name -> Core ()
processRewriteRule fc checked lemmaName
    = do defs <- get Ctxt
         ns <- lookupCtxtName lemmaName (gamma defs)
         case ns of
              [] => undefinedName fc lemmaName
              (_ :: _ :: _) => throw (AmbiguousName fc (map (\(n, _, _) => n) ns))
              [(fullName, _, gdef)] =>
                do let failure = throw (GenericMsg fc $
                           "Definitional rewrite " ++ show fullName ++
                           " requires a defined, total equality lemma")
                   let PMDef {} = definition gdef
                         | _ => failure
                   True <- proofIsDefined defs fullName
                     | False => failure
                   IsTerminating <- checkTotal fc fullName
                     | _ => failure
                   IsCovering <- isCovering <$> getTotality fc fullName
                     | _ => failure
                   let (_ ** (env, body)) = peelPis [] (type gdef)
                   Just (lhsTm, rhsTm) <- extractEqSides checked defs env body
                       | Nothing => throw (GenericMsg fc $
                           "Type of " ++ show lemmaName ++
                           (if checked then " must end in a homogeneous equality"
                                       else " is not an equality: expected (a = b) or Pi .. -> ... -> a = b"))
                   let rule = MkTransform (if checked then CheckedRewrite else DefinitionalRewrite) fullName env lhsTm rhsTm
                   checkTransformRegistration fc rule
                   addTransform fc rule
                   addHash (the Int (if checked then 1 else 0))
                   addHashWithNames fullName
                   addHashWithNames lhsTm
                   addHashWithNames rhsTm
                   log "rewrite.rule" 3 $
                       "Added rewrite rule from " ++ show fullName
