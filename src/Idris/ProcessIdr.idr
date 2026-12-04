module Idris.ProcessIdr

import Core.Context
import Core.Context.Log

import Compiler.RefC.RefC
import Compiler.Scheme.Chez
import Compiler.Scheme.ChezSep
import Compiler.Scheme.Racket
import Compiler.Scheme.Gambit
import Compiler.ES.Node
import Compiler.ES.Javascript
import Compiler.Common
import Compiler.Inline
import Compiler.Interpreter.VMCode

import Core.Binary
import Core.Directory
import Core.Env
import Core.Hash
import Core.Metadata
import Core.Transform
import Core.Unify

import Parser.Unlit

import TTImp.Elab.App
import TTImp.Elab.Check
import TTImp.ProcessDecls
import TTImp.ProcessDecls.Totality
import TTImp.TTImp

import Idris.Desugar
import Idris.Desugar.Mutual
import Idris.Parser
import Idris.REPL.Common
import Idris.Syntax
import Idris.Syntax.TTC
import Idris.Pretty
import Idris.Doc.String

import Data.List
import Data.SortedMap
import Data.String

import Libraries.Data.NameMap

import System.File

%default covering

-- If we're on an incremental codegen, check to see if the ttc was
-- built with incremental.
export
missingIncremental : {auto c : Ref Ctxt Defs} ->
                   String -> Core Bool
missingIncremental ttcFile
  = catch (do s <- getSession
              if s.codegen `elem` s.incrementalCGs
                then do
                  incData <- readIncData ttcFile
                  pure $ isNothing $ lookup s.codegen incData
                else
                  pure False)
          (\error => pure False)

-- Infer a bound from a direct projection or a call with a matching declared bound.
-- Work before installing the claim, so callers only ever see the qualified type.
inferProjectionBound : {auto c : Ref Ctxt Defs} ->
                       {auto u : Ref UST UState} ->
                       {auto s : Ref Syn SyntaxInfo} ->
                       {auto m : Ref MD Metadata} ->
                       {auto o : Ref ROpts REPLOpts} ->
                       PDecl -> PDecl -> Core PDecl
inferProjectionBound claim@(MkWithData cfc
                       (PClaim (MkPClaim qty vis opts ty@(MkWithData tfc (MkPTy names doc original)))))
                     body@(MkWithData _ (PDef (MkPatClause fc lhs rhs [] :: clauses))) =
  case !(inferSimple) of
    Just inferred => pure inferred
    Nothing => case probeParameters original of
      Just (name, params, bindings) => do
        defs <- get Ctxt
        levelNames <- filterM (isLevelBinder defs) params
        if null levelNames
           then pure claim
           else inferBody name (map fst levelNames) bindings []
      Nothing => pure claim
  where
    builtin : String -> Name
    builtin root = NS builtinNS (UN (Basic root))

    qualifiedClaim : PTerm -> PDecl
    qualifiedClaim qualified =
      MkWithData cfc (PClaim (MkPClaim qty vis opts (MkWithData tfc (MkPTy names doc qualified))))

    publish : Name -> PTerm -> Core PDecl
    publish name qualified = do
      recordWarning (GenericWarn fc
        "Inferred universe bound in \{show name}: \{show qualified}")
      pure (qualifiedClaim qualified)

    arguments : PTerm -> List Name -> Maybe (Name, List Name)
    arguments (PApp _ f (PRef _ n)) args = arguments f (n :: args)
    arguments (PRef _ n) args = Just (n, args)
    arguments _ _ = Nothing

    signature : PTerm -> Maybe (List (Name, PTerm), PTerm)
    signature (NewPi (MkWithData _
                (MkPBinderScope (MkPBinder Explicit (MkBasicMultiBinder _ ns ty)) rest))) =
      do (args, out) <- signature rest
         pure (map (\n => (n.val, ty)) (forget ns) ++ args, out)
    signature (NewPi {}) = Nothing
    signature (PPi _ _ Explicit (Just n) ty rest) =
      do (args, out) <- signature rest
         pure ((n, ty) :: args, out)
    signature (PPi {}) = Nothing
    signature out = Just ([], out)

    level : PTerm -> Maybe (Name, PTerm, UnivLevel)
    level tm@(PRef _ n) = Just (n, tm, UVar n)
    level (PBracketed _ tm) = level tm
    level (PApp loc (PRef _ n) arg) =
      if n == UN (Basic "lsuc") || n == builtin "lsuc"
         then do (root, checked, expr) <- level arg
                 pure (root, PApp loc (PRef loc (builtin "lsuc")) checked, USucc expr)
         else Nothing
    level _ = Nothing

    levelType : List (Name, PTerm) -> Name -> Maybe Name
    levelType args n =
      case lookup n args of
           Just (PRef _ ty) => if ty `elem` map fst args then Nothing else Just ty
           _ => Nothing

    variable : Name -> Bool
    variable (UN n) = isPatternVariable n
    variable _ = False

    project : List Name -> PTerm -> Name -> Maybe (Name, List (Name, Name), Name)
    project names lhs rhs = do
      (fname, patterns) <- arguments lhs []
      guard (length patterns == length names && length patterns == length (nub patterns))
      parameter <- lookup rhs (zip patterns names)
      guard (variable rhs)
      pure (fname, zip names patterns, parameter)

    preservesLevel : List Name -> List (Name, Name) -> Name -> Bool
    preservesLevel names bindings levelParam =
      case lookup levelParam bindings of
           Just pat => variable pat
           Nothing => False

    projectClause : List Name -> PTerm -> PTerm ->
                    Maybe (Name, List (Name, Name), Name, Maybe (Name, List Name))
    projectClause names lhs (PRef _ result) =
      do (fn, bindings, projected) <- project names lhs result
         pure (fn, bindings, projected, Nothing)
    projectClause names lhs body =
      do (helper, actual) <- arguments body []
         [_, _, result] <- pure actual | _ => Nothing
         (fn, bindings, projected) <- project names lhs result
         guard (helper /= fn && not (helper `elem` map snd bindings))
         formal <- traverse (\arg => lookup arg (map (\(x, y) => (y, x)) bindings)) actual
         pure (fn, bindings, projected, Just (helper, formal))

    sameProjection : Name -> List Name -> Name -> Name -> Name -> PClause ->
                     Maybe (Maybe (Name, List Name))
    sameProjection fn names parameter l r (MkPatClause _ lhs body []) = do
      (name, bindings, projected, call) <- projectClause names lhs body
      guard (name == fn && projected == parameter &&
             preservesLevel names bindings l && preservesLevel names bindings r)
      pure call
    sameProjection _ _ _ _ _ _ = Nothing

    callLevel : {scope : _} -> List Name -> Term scope -> Core (Maybe UnivLevel)
    callLevel mapping (Local _ _ idx _) = pure (UVar <$> head' (drop idx mapping))
    callLevel _ (Ref _ _ n) = do
      full <- getFullName n
      pure (if full == builtin "lzero" || full == builtin "LZero" then Just UZero else Nothing)
    callLevel mapping (App _ (App _ (Ref _ _ n) l) r) = do
      full <- getFullName n
      if full == builtin "lmax" || full == builtin "LMax"
         then do lower <- callLevel mapping l
                 upper <- callLevel mapping r
                 pure (UMax <$> lower <*> upper)
         else pure Nothing
    callLevel mapping (App _ (Ref _ _ n) k) =
      do full <- getFullName n
         if full == builtin "lsuc" || full == builtin "LSuc"
            then map (map USucc) (callLevel mapping k)
            else pure Nothing
    callLevel _ _ = pure Nothing

    readProof : {scope : _} -> List Name -> Term scope -> Core (Maybe (UnivLevel, UnivLevel))
    readProof mapping proofTy =
      case getFnArgs proofTy of
           (Ref _ _ name, [lower, upper]) =>
             if !(getFullName name) == builtin "LevelLTE"
                then do l <- callLevel mapping lower
                        r <- callLevel mapping upper
                        pure ((,) <$> l <*> r)
                else pure Nothing
           _ => pure Nothing

    readBound : {scope : _} -> List Name -> List Name -> Term scope ->
                Core (Maybe (UnivLevel, UnivLevel))
    readBound mapping (arg :: args) (Bind _ _ (Pi _ _ Explicit _) body) =
      readBound (arg :: mapping) args body
    readBound mapping [] (Bind _ _ (Pi _ qty AutoImplicit proofTy) _) =
      if isErased qty then readProof mapping proofTy else pure Nothing
    readBound _ _ _ = pure Nothing

    matchesBound : Defs -> (UnivLevel, UnivLevel) -> (Name, List Name) -> Core Bool
    matchesBound defs relation (helper, args) =
      case !(lookupCtxtName helper (gamma defs)) of
           [(_, _, def)] => pure (!(readBound [] args (type def)) == Just relation)
           _ => pure False

    readGoal : {scope : _} -> List Name -> Term scope -> Core (Maybe (UnivLevel, UnivLevel))
    readGoal names (Bind _ n (Pi {}) body) = readGoal (n :: names) body
    readGoal names (Bind _ n (Let {}) body) = readGoal (n :: names) body
    readGoal names goal = readProof names goal

    missingBound : Error -> Core (Maybe (UnivLevel, UnivLevel))
    missingBound (InRHS _ _ err) = missingBound err
    missingBound (WhenUnifying _ _ _ _ _ err) = missingBound err
    missingBound (CantSolveGoal {vars} _ _ _ goal _) = readGoal vars goal
    missingBound (UniverseInconsistency _ l r "") = pure (Just (l, r))
    missingBound _ = pure Nothing

    rebaseBound : List (FC, List (Name, Name)) -> Error ->
                  Core (Maybe (UnivLevel, UnivLevel))
    rebaseBound bindings err@(InRHS loc _ _) =
      case lookup loc bindings of
        Just names => do
          let renaming = fromList (map (\(actual, formal) => (actual, UVar formal)) names)
          map (map (\(l, r) => (substUnivLevel renaming l, substUnivLevel renaming r)))
              (missingBound err)
        Nothing => pure Nothing
    rebaseBound _ _ = pure Nothing

    -- Discard the staged context and all elaborator metadata after each trial.
    probeBound : List (FC, List (Name, Name)) -> PDecl -> Core (Either (Maybe (UnivLevel, UnivLevel)) ())
    probeBound bindings candidate = do
      ust <- get UST
      syn <- get Syn
      md <- get MD
      repl <- get ROpts
      defs <- branch
      err <- catch
        (do traverse_ (\decl => do
              imp <- desugarDecl [] decl
              traverse_ (Check.processDecl [] (MkNested []) Env.empty) imp) [candidate, body]
            checkDelayedHoles)
        (pure . Just)
      result <- catch (case err of
                         Nothing => pure (Right ())
                         Just e => Left <$> rebaseBound bindings e)
                      (const (pure (Left Nothing)))
      log "unify" 3 "Universe bound probe: \{show err}"
      put UST ust
      put Syn syn
      put MD md
      put ROpts repl
      put Ctxt defs
      pure result

    -- Only retry syntax that cannot run elaborator scripts or declarations.
    probeTerm : Name -> PTerm -> Bool
    probeTerm fn (PRef _ n) = nameRoot n /= nameRoot fn
    probeTerm fn (PApp _ op arg) = probeTerm fn op && probeTerm fn arg
    probeTerm fn (PNamedApp _ op _ arg) = probeTerm fn op && probeTerm fn arg
    probeTerm fn (PAutoApp _ op arg) = probeTerm fn op && probeTerm fn arg
    probeTerm fn (PIfThenElse _ test yes no) =
      probeTerm fn test && probeTerm fn yes && probeTerm fn no
    probeTerm fn (PBracketed _ tm) = probeTerm fn tm
    probeTerm fn (PLet _ _ (PRef _ _) (PImplicit _) value rest []) =
      probeTerm fn value && probeTerm fn rest
    probeTerm fn (PCase _ [] scrutinee branches) =
      probeTerm fn scrutinee &&
        all (\case
          MkPatClause _ (PRef _ pat) body [] =>
            (nameRoot pat == "True" || nameRoot pat == "False") && probeTerm fn body
          _ => False) branches
    probeTerm _ (PType _) = True
    probeTerm _ (PPrimVal _ _) = True
    probeTerm _ _ = False

    probeClause : Name -> List Name -> PClause -> Maybe (FC, List (Name, Name))
    probeClause fn formals (MkPatClause loc lhs body []) = do
      (name, patterns) <- arguments lhs []
      guard (name == fn && length patterns == length formals &&
             length patterns == length (nub patterns) && probeTerm fn body)
      pure (loc, filter (variable . fst) (zip patterns formals))
    probeClause _ _ _ = Nothing

    probeParameters : PTerm -> Maybe (Name, List (Name, PTerm), List (FC, List (Name, Name)))
    probeParameters sig = do
      guard (null opts)
      (fn, _) <- arguments lhs []
      guard (ty.nameList == [fn])
      (params, result) <- signature sig
      guard (probeTerm fn result && all (probeTerm fn . snd) params)
      bindings <- traverse (probeClause fn (map fst params)) (MkPatClause fc lhs rhs [] :: clauses)
      pure (fn, params, bindings)

    isLevelBinder : Defs -> (Name, PTerm) -> Core Bool
    isLevelBinder defs (_, PRef _ n) =
      case !(lookupCtxtName n (gamma defs)) of
        [(_, _, ty)] => pure (fullname ty == builtin "Level")
        _ => pure False
    isLevelBinder _ _ = pure False

    surfaceLevel : UnivLevel -> PTerm
    surfaceLevel UZero = PRef fc (builtin "lzero")
    surfaceLevel (UVar n) = PRef fc n
    surfaceLevel (USucc u) = papply fc (PRef fc (builtin "lsuc")) [operand u]
      where
        operand : UnivLevel -> PTerm
        operand u@(USucc _) = PBracketed fc (surfaceLevel u)
        operand u@(UMax _ _) = PBracketed fc (surfaceLevel u)
        operand u = surfaceLevel u
    surfaceLevel (UMax l r) = papply fc (PRef fc (builtin "lmax"))
                                      [PBracketed fc (surfaceLevel l), PBracketed fc (surfaceLevel r)]

    appendBound : Nat -> PTerm -> PTerm -> PTerm
    appendBound idx evidence (NewPi (MkWithData pfc (MkPBinderScope binder rest))) =
      NewPi (MkWithData pfc (MkPBinderScope binder (appendBound idx evidence rest)))
    appendBound idx evidence (PPi pfc qty info name arg rest) =
      PPi pfc qty info name arg (appendBound idx evidence rest)
    appendBound idx evidence ret =
      PPi fc erased AutoImplicit (Just (MN "universeBound" (cast idx))) evidence ret

    qualify : List (UnivLevel, UnivLevel) -> PTerm
    qualify bounds =
      foldl (\ty, (idx, (l, r)) =>
        let evidence = papply fc (PRef fc (builtin "LevelLTE"))
                        [PBracketed fc (surfaceLevel l), PBracketed fc (surfaceLevel r)]
         in appendBound idx evidence ty) original (zip [0 .. length bounds] bounds)

    satisfiable : List Name -> List (UnivLevel, UnivLevel) -> Bool
    satisfiable params bounds =
      let fresh = map (\i => UVar (MN "u" (cast i))) [0 .. length params]
          subst = fromList (zip params fresh)
          constraints = map (\(l, r) => (substUnivLevel subst l, substUnivLevel subst r)) bounds
       in case solveUniverse constraints of
            Left _ => False
            Right _ => True

    inferBody : Name -> List Name -> List (FC, List (Name, Name)) ->
                List (UnivLevel, UnivLevel) -> Core PDecl
    inferBody fn params bindings bounds = do
      let qualified = qualify bounds
      result <- probeBound bindings (qualifiedClaim qualified)
      case result of
        Right () => if null bounds then pure claim else publish fn qualified
        Left (Just bound) =>
          if not (bound `elem` bounds) &&
             all (\n => n `elem` params) (requirementNames bound) &&
             satisfiable params (bound :: bounds)
             then inferBody fn params bindings (bounds ++ [bound])
             else pure claim
        Left Nothing => pure claim

    infer : PTerm -> Maybe (Name, (PTerm, PTerm), (UnivLevel, UnivLevel),
                             List (Name, Name), List (Name, List Name))
    infer signatureTerm = do
      (args, PApp _ (PType _) upper) <- signature signatureTerm | _ => Nothing
      let names = map fst args
      guard (length names == length (nub names))
      (fname, bindings, projected, call) <- projectClause names lhs rhs
      guard (ty.nameList == [fname])
      PApp _ (PType _) lower <- lookup projected args | _ => Nothing
      (l, lowerBound, lowerLevel) <- level lower
      (r, upperBound, upperLevel) <- level upper
      -- Distinct params can satisfy a finite successor bound.
      guard (l /= r && preservesLevel names bindings l && preservesLevel names bindings r)
      otherCalls <- traverse (sameProjection fname names projected l r) clauses
      lt <- levelType args l
      rt <- levelType args r
      -- Permit one Boolean selector. Other arguments might already carry
      -- evidence, which this syntactic rule does not analyse.
      selectors <- case filter (\n => n /= l && n /= r && n /= projected) names of
                        [] => Just []
                        [sel] => do boolType <- levelType args sel
                                    pure [(boolType, NS (mkNamespace "Prelude.Basics") (UN (Basic "Bool")))]
                        _ => Nothing
      let types = (lt, builtin "Level") :: (rt, builtin "Level") :: selectors
      pure (fname, (lowerBound, upperBound), (lowerLevel, upperLevel), types,
            catMaybes (call :: otherCalls))

    inferSimple : Core (Maybe PDecl)
    inferSimple =
      case infer original of
        Nothing => pure Nothing
        Just (name, (lower, upper), relation, parameterTypes, calls) => do
          defs <- get Ctxt
          resolvedTypes <- traverse (\(n, expected) =>
            case !(lookupCtxtName n (gamma defs)) of
              [(_, _, def)] => pure (fullname def == expected)
              _ => pure False) parameterTypes
          evidenceType <- lookupCtxtExact (builtin "LevelLTE") (gamma defs)
          inferred <- if isJust evidenceType && all id resolvedTypes
                         then all id <$> traverse (matchesBound defs relation) calls
                         else pure False
          if inferred
             then let evidence = papply fc (PRef fc (builtin "LevelLTE"))
                                      [PBracketed fc lower, PBracketed fc upper]
                   in Just <$> publish name (appendBound 0 evidence original)
             else pure Nothing

inferProjectionBound claim _ = pure claim

processDecls : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto m : Ref MD Metadata} ->
               {auto o : Ref ROpts REPLOpts} ->
               Bool -> List PDecl -> Core (List Error)

processDecl : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto m : Ref MD Metadata} ->
              {auto o : Ref ROpts REPLOpts} ->
              PDecl -> Core (List Error)

-- Special cases to avoid treating these big blocks as units
-- This should give us better error recovery (the whole block won't fail
-- as soon as one of the definitions fails)
processDecl (MkWithData _ $ PNamespace ns ps)
    = withExtendedNS ns $ processDecls True ps
processDecl (MkWithData _ $ PMutual ps)
    = let (tys, defs) = splitMutual ps in
      processDecls False (tys ++ defs)

processDecl decl
    = catch (do impdecls <- desugarDecl [] decl
                traverse_ (Check.processDecl [] (MkNested []) Env.empty) impdecls
                pure [])
            (\err => do giveUpConstraints -- or we'll keep trying...
                        pure [err])

processDecls infer decls
    = do errs <- sequential decls
         Nothing <- checkDelayedHoles
             | Just err => pure (if null errs then [err] else errs)
         pure errs
  where
    sequential : List PDecl -> Core (List Error)
    sequential [] = pure []
    sequential (decl :: rest) =
      do decl <- case rest of
                      next :: _ => if infer then inferProjectionBound decl next else pure decl
                      [] => pure decl
         errors <- processDecl decl
         pure (errors ++ !(sequential rest))

-- Names intentionally forward-declared in the compiler source
-- and defined in a later module.  Suppressed from NeverDefined.
export
knownForwardDecls : List Name
knownForwardDecls
  = [ NS (mkNamespace "Core.Context")     (UN $ Basic "decode")
    , NS (mkNamespace "Core.Unify")       (UN $ Basic "search")
    , NS (mkNamespace "TTImp.Elab.Check") (UN $ Basic "check")
    , NS (mkNamespace "TTImp.Elab.Check") (UN $ Basic "checkImp")
    , NS (mkNamespace "TTImp.Elab.Check") (UN $ Basic "processDecl")
    ]

-- Warn for every name in the current module's toSave set that was declared
-- but never defined (no clauses).  Both pure forward declarations (ForwardDecl
-- flag still set) and names whose clause elaboration was attempted but failed
-- (ForwardDecl cleared, definition still None) are handled in a single
-- traversal so that warning order matches declaration order in the module.
--
-- All warnings go through recordWarning rather than the immediate emitWarning
-- so they are queued alongside other per-declaration warnings (e.g.
-- ShadowingLocalBindings) and emitted together in the correct order when
-- emitWarningsAndErrors flushes the queue.
--
-- Compiler-internal cross-module forward declarations (knownForwardDecls)
-- are excluded to avoid spurious warnings during a self-hosted build.
checkNeverDefined : {auto c : Ref Ctxt Defs} ->
                    Core ()
checkNeverDefined
    = do defs <- get Ctxt
         traverse_ check (NameMap.keys (toSave defs))
  where
    check : Name -> Core ()
    check n
        = when (isUserName n && not (n `elem` knownForwardDecls)) $ do
            defs <- get Ctxt
            Just gdef <- lookupCtxtExact n (gamma defs)
              | Nothing => pure ()
            let None = definition gdef
              | _ => pure ()
            recordWarning (NeverDefined (location gdef) n)

readModule : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             (full : Bool) -> -- load everything transitively (needed for REPL and compiling)
             FC ->
             (visible : Bool) -> -- Is import visible to top level module?
             (imp : ModuleIdent) -> -- Module name to import
             (as : Namespace) -> -- Namespace to import into
             Core ()
readModule full loc vis imp as
    = do defs <- get Ctxt
         let False = (imp, vis, as) `elem` map snd (allImported defs)
             | True => when vis (setVisible (miAsNamespace imp))
         Right fname <- nsToPath loc imp
               | Left err => throw err
         Just (syn, hash, more) <- readFromTTC False {extra = SyntaxInfo}
                                                  loc vis fname imp as
              | Nothing => when vis (setVisible (miAsNamespace imp)) -- already loaded, just set visibility
         extendSyn syn

         defs <- get Ctxt
         modNS <- getNS
         when vis $ setVisible (miAsNamespace imp)
         traverse_ (\ mimp =>
                       do let m = fst mimp
                          let reexp = fst (snd mimp)
                          let as = snd (snd mimp)
                          when (reexp || full) $ readModule full loc reexp m as) more
         setNS modNS

-- Check if a name is in a given namespace
nameInNamespace : Namespace -> Name -> Bool
nameInNamespace ns (NS nsp _) = ns == nsp
nameInNamespace _ _ = False

-- Get the user name root for comparison
getUserName : Name -> Maybe String
getUserName (NS _ n) = getUserName n
getUserName (UN (Basic n)) = Just n
getUserName (UN (Field n)) = Just n
getUserName (UN Underscore) = Nothing
getUserName (MN n _) = Just n
getUserName (PV n _) = getUserName n
getUserName (DN _ n) = getUserName n
getUserName (Nested _ n) = getUserName n
getUserName (CaseBlock n _) = Just n
getUserName (WithBlock n _) = Just n
getUserName (Resolved i) = Just (show i)

-- Check if a name matches the user-provided name (by user name root)
matchesName : Name -> Name -> Bool
matchesName ctxName userName =
    case (getUserName ctxName, getUserName userName) of
         (Just c, Just u) => c == u
         _ => False

-- Find the fully qualified name in a namespace matching a user-provided name
findNameInNS : {auto c : Ref Ctxt Defs} ->
               Namespace -> Name -> Core (Maybe Name)
findNameInNS ns userName
    = do defs <- get Ctxt
         allNsNames <- filter (nameInNamespace ns) <$> allNames (gamma defs)
         case filter (\n => matchesName n userName) allNsNames of
              (n :: _) => pure (Just n)
              [] => pure Nothing

-- Apply import specification by hiding names that shouldn't be visible
-- and setting up aliases for renamed imports
applyImportSpec : {auto c : Ref Ctxt Defs} ->
                  Import -> Core ()
applyImportSpec imp
    = case spec imp of
         Unrestricted => pure ()  -- Nothing to hide
         Hiding hideNs =>
             -- Hide the specified names
             do defs <- get Ctxt
                let ns = miAsNamespace (path imp)
                allNsNames <- filter (nameInNamespace ns) <$> allNames (gamma defs)
                traverse_ (hide (loc imp)) (filter (\n => any (matchesName n) hideNs) allNsNames)
         Explicit explNames =>
             -- Hide everything in the imported namespace except the explicit names
             do defs <- get Ctxt
                let ns = miAsNamespace (path imp)
                let targetNS = nameAs imp
                allNsNames <- filter (nameInNamespace ns) <$> allNames (gamma defs)
                let explicitUserNames = map fst explNames
                traverse_ (hide (loc imp)) (filter (\n => not (any (matchesName n) explicitUserNames)) allNsNames)
                traverse_ (processExplicitImport ns targetNS) explNames
  where
    processExplicitImport : Namespace -> Namespace -> (Name, Maybe Name) -> Core ()
    processExplicitImport srcNS targetNS (userName, mAlias)
        = do mFullName <- findNameInNS srcNS userName
             case mFullName of
                  Nothing => pure ()
                  Just fullName =>
                       case mAlias of
                            Nothing => pure ()
                            Just aliasName =>
                                 do let aliasFull = NS targetNS aliasName
                                    addContextDirectAlias aliasFull fullName
                                    hide (loc imp) fullName

readImport : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             Bool -> Import -> Core ()
readImport full imp
    = do readModule full (loc imp) True (path imp) (nameAs imp)
         applyImportSpec imp
         addImported (path imp, reexport imp, nameAs imp)

||| Adds new import to the namespace without changing the current top-level namespace
export
addImport : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto s : Ref Syn SyntaxInfo} ->
            Import -> Core ()
addImport imp
    = do topNS <- getNS
         syntax <- get Syn
         Right () <- tryErrorUnify {unResolve = True} $ do
           readImport True imp
           checkImportedTransforms (loc imp)
           setNS topNS
           | Left err => do put Syn syntax
                            throw err
         pure ()

export
readImportMeta : {auto c : Ref Ctxt Defs} ->
                 Import -> Core (Bool, (Namespace, Int))
readImportMeta imp
    = do Right ttcFileName <- nsToPath (loc imp) (path imp)
               | Left err => throw err
         (_, interfaceHash) <- readHashes ttcFileName
         pure (reexport imp, (nameAs imp, interfaceHash))

prelude : Import
prelude = MkImport (MkFC (Virtual Interactive) (0, 0) (0, 0)) False
                     (nsAsModuleIdent preludeNS) preludeNS Unrestricted

export
readPrelude : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto s : Ref Syn SyntaxInfo} ->
              Bool -> Core ()
readPrelude full
    = do readImport full prelude
         setNS mainNS

-- Import a TTC for use as the main file (e.g. at the REPL)
export
readAsMain : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             (fname : String) -> Core ()
readAsMain fname
    = do Just (syn, _, more) <- readFromTTC {extra = SyntaxInfo}
                                             True EmptyFC True fname (nsAsModuleIdent emptyNS) emptyNS
              | Nothing => throw (InternalError "Already loaded")

         replNS <- getNS
         replNestedNS <- getNestedNS
         extendSyn syn

         -- Read the main file's top level imported modules, so we have access
         -- to their names (and any of their public imports)
         ustm <- get UST
         traverse_ (\ mimp =>
                       do let m = fst mimp
                          let as = snd (snd mimp)
                          readModule True emptyFC True m as
                          addImported (m, True, as)) more

         -- also load the prelude, if required, so that we have access to it
         -- at the REPL.
         when (not (noprelude !getSession)) $
              readModule True emptyFC True (nsAsModuleIdent preludeNS) preludeNS
         checkImportedTransforms EmptyFC

         -- We're in the namespace from the first TTC, so use the next name
         -- from that for the fresh metavariable name generation
         -- TODO: Maybe we should record this per namespace, since this is
         -- a little bit of a hack? Or maybe that will have too much overhead.
         update UST { nextName := nextName ustm }

         setNS replNS
         setNestedNS replNestedNS

addPrelude : List Import -> List Import
addPrelude imps
  = if not (nsAsModuleIdent preludeNS `elem` map path imps)
       then prelude :: imps
       else imps

export
readHeaderSource : {auto c : Ref Ctxt Defs} ->
                   {auto o : Ref ROpts REPLOpts} ->
                   (path : String) -> ModuleIdent -> String -> Core Module
readHeaderSource path origin res = do
  -- Stop at the first :, that's definitely not part of the header, to
  -- save lexing the whole file unnecessarily
  setCurrentElabSource res -- for error printing purposes
  let Right (ws, decor, mod)
     = runParserTo (PhysicalIdrSrc origin)
                   (isLitFile path) (is ':') res
                   (progHdr (PhysicalIdrSrc origin))
     | Left err => throw err
  traverse_ recordWarning ws
  pure mod

export
readHeader : {auto c : Ref Ctxt Defs} ->
             {auto o : Ref ROpts REPLOpts} ->
             (path : String) -> (origin : ModuleIdent) -> Core Module
readHeader path origin
    = do Right res <- coreLift (readFile path)
            | Left err => throw (FileErr path err)
         readHeaderSource path origin res

%foreign "scheme:collect"
prim__gc : Int -> PrimIO ()

gc : IO ()
gc = primIO $ prim__gc 4

export
addPublicHash : {auto c : Ref Ctxt Defs} ->
                (Bool, (Namespace, Int)) -> Core ()
addPublicHash (True, (mod, h)) = do addHash mod
                                    addHash h
                                    log "module.hash" 15 "Adding hash for a public import of \{show mod}"
addPublicHash _ = pure ()

||| Determine if the TTC is outdated based on any of the given
||| source or dependency source file names.
export
isTTCOutdated : {auto c : Ref Ctxt Defs} ->
                (ttcFile : String) ->
                (sourceFiles : List String) ->
                Core Bool
isTTCOutdated ttcFile sourceFiles
  = do ttcTime  <- modTime ttcFile
       srcTimes <- traverse modTime sourceFiles
       log "module.hash" 20 $
         unlines $
           "Checking whether source code mod times are newer than \{show ttcTime}; src times:"
           :: zipWith (\ src, tm => "\{src} : \{show tm}") sourceFiles srcTimes
       pure $ any (>= ttcTime) srcTimes

||| If the source files hash hasn't changed
export
unchangedHash : (hashFn : Maybe String) -> (ttcFileName : String) -> (sourceFileName : String) -> Core Bool
unchangedHash hashFn ttcFileName sourceFileName
  = do Just sourceCodeHash        <- hashFileWith hashFn sourceFileName
             | _ => pure False
       (Just storedSourceHash, _) <- readHashes ttcFileName
             | _ => pure False
       pure $ sourceCodeHash == storedSourceHash

export
getCG : {auto o : Ref ROpts REPLOpts} ->
        CG -> Core (Maybe Codegen)
getCG Chez = pure $ Just codegenChez
getCG ChezSep = pure $ Just codegenChezSep
getCG Racket = pure $ Just codegenRacket
getCG Gambit = pure $ Just codegenGambit
getCG Node = pure $ Just codegenNode
getCG Javascript = pure $ Just codegenJavascript
getCG RefC = pure $ Just codegenRefC
getCG VMCodeInterp = pure $ Just codegenVMCodeInterp
getCG (Other s) = getCodegen s

export
findCG : {auto o : Ref ROpts REPLOpts} ->
         {auto c : Ref Ctxt Defs} -> Core (Maybe Codegen)
findCG
    = do defs <- get Ctxt
         getCG (codegen (session (options defs)))

export
importsWithPrelude : Session -> Module -> List Import
importsWithPrelude session header =
  if session.noprelude || moduleNS header == nsAsModuleIdent preludeNS
     then imports header
     else addPrelude (imports header)

export
sourceIsUnchanged : {auto c : Ref Ctxt Defs} ->
                    Bool -> Maybe String -> String -> String -> Core Bool
sourceIsUnchanged True (Just hashFn) ttc src = do
  Just digest <- hashFileWith (Just hashFn) src
    | Nothing => sourceIsUnchanged False Nothing ttc src
  (stored, _) <- readHashes ttc
  pure (stored == Just digest)
sourceIsUnchanged _ _ ttc src = not <$> isTTCOutdated ttc [src]

||| Process everything in the module; return the syntax information which
||| needs to be written to the TTC (e.g. exported infix operators)
||| Returns 'Nothing' if it didn't reload anything
processMod : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto m : Ref MD Metadata} ->
             {auto o : Ref ROpts REPLOpts} ->
             Bool ->
             (sourceFileName : String) ->
             (ttcFileName : Maybe String) ->
             (msg : Doc IdrisAnn) ->
             (sourcecode : String) ->
             (origin : ModuleIdent) ->
             Core (Maybe (List Error))
processMod output sourceFileName ttcFileName msg sourcecode origin
    = catch (do
        setCurrentElabSource sourcecode
        session <- getSession

        -- Just read the header to start with (this is to get the imports and
        -- see if we can avoid rebuilding if none have changed)
        moduleHeader <- readHeaderSource sourceFileName origin sourcecode
        let ns = moduleNS moduleHeader

        -- Add an implicit prelude import
        let allImports = importsWithPrelude session moduleHeader
        importMetas <- traverse readImportMeta allImports
        let importInterfaceHashes = snd <$> importMetas
        defs <- get Ctxt
        upToDate <- case ttcFileName of
          Nothing => pure False
          Just ttc => do
            unchanged <- sourceIsUnchanged session.checkHashesInsteadOfModTime defs.options.hashFn ttc sourceFileName
            stored <- readImportHashes ttc
            incrementalOK <- not <$> missingIncremental ttc
            pure (unchanged && sort importInterfaceHashes == sort stored && incrementalOK)

        -- If neither the source nor the interface hashes of imports have changed then no rebuilding is needed
        if upToDate
           then -- Hashes the same, source up to date, just set the ns
                -- for the REPL
                do setNS (miAsNamespace ns)
                   pure Nothing
           else -- needs rebuilding
             do when output $ iputStrLn msg
                Right (ws, MkState decor hnames, mod) <-
                    logTime 2 ("Parsing " ++ sourceFileName) $
                      pure $ runParser (PhysicalIdrSrc origin)
                                       (isLitFile sourceFileName)
                                       sourcecode
                                       (do p <- prog (PhysicalIdrSrc origin); eoi; pure p)
                  | Left err => pure (Just [err])
                traverse_ recordWarning ws

                -- save the doc info for the current module
                log "doc.module" 10 $ unlines
                  [ "Recording doc", documentation moduleHeader
                  , "and imports " ++ show (imports moduleHeader)
                  , "for module " ++ show (moduleNS moduleHeader)
                  ]
                addModDocInfo
                  (moduleNS moduleHeader)
                  (documentation moduleHeader)
                  (filter reexport $ imports moduleHeader)

                addSemanticDecorations decor
                update Syn { holeNames := hnames }

                initHash
                traverse_ addPublicHash (sort importMetas)
                resetNextVar
                when (ns /= nsAsModuleIdent mainNS) $
                      when (ns /= origin) $
                          throw (GenericMsg mod.headerLoc
                                   ("Module name " ++ show ns ++
                                    " does not match file name " ++ show sourceFileName))

                -- read import ttcs in full here
                -- Note: We should only import .ttc - assumption is that there's
                -- a phase before this which builds the dependency graph
                -- (also that we only build child dependencies if rebuilding
                -- changes the interface - will need to store a hash in .ttc!)
                logTime 2 "Reading imports" $
                   traverse_ (readImport False) allImports

                checkImportedTransforms mod.headerLoc

                -- Before we process the source, make sure the "hide_everywhere"
                -- names are set to private (TODO, maybe if we want this?)
--                 defs <- get Ctxt
--                 traverse (\x => setVisibility emptyFC x Private) (hiddenNames defs)
                setNS (miAsNamespace ns)
                errs <- logTime 2 "Processing decls" $
                            processDecls True (decls mod)
                logTime 3 "Checking never-defined declarations" $
                    checkNeverDefined
                totErrs <- logTime 3 ("Totality check overall")
                            getTotalityErrors
                univErrs <- if isNil errs
                               then validateUniverseCalls
                               else pure []
                let errs = errs ++ totErrs ++ univErrs
--                 coreLift $ gc

                when (isJust ttcFileName && isNil errs) $
                   logTime 2 "Compile defs" $ compileAndInlineAll

                -- Save the import hashes for the imports we just read.
                -- If they haven't changed next time, and the source
                -- file hasn't changed, no need to rebuild.
                update Ctxt { importHashes := importInterfaceHashes }
                pure (Just errs))
          (\err => pure (Just [err]))

||| Elaborate editor text without updating the module's on-disk artefacts.
export
processBuffer : {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto s : Ref Syn SyntaxInfo} ->
                {auto m : Ref MD Metadata} ->
                {auto o : Ref ROpts REPLOpts} ->
                String -> ModuleIdent -> String -> Core (List Error)
processBuffer path origin source =
  fromMaybe [] <$> processMod False path Nothing (pretty0 "") source origin

-- Process a file. Returns any errors, rather than throwing them, because there
-- might be lots of errors collected across a whole file.
processFile : {auto c : Ref Ctxt Defs} ->
          {auto m : Ref MD Metadata} ->
          {auto u : Ref UST UState} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          Bool ->
          (msgPrefix : Doc IdrisAnn) ->
          (buildMsg : Doc IdrisAnn) ->
          FileName ->
          (moduleIdent : ModuleIdent) ->
          Core (List Error)
processFile output msgPrefix buildMsg sourceFileName ident
    = do Right res <- coreLift (readFile sourceFileName)
               | Left err => pure [FileErr sourceFileName err]
         catch (do ttcFileName <- getTTCFileName sourceFileName "ttc"
                   Just errs <- logTime 1 ("Elaborating " ++ sourceFileName) $
                                   processMod output sourceFileName (Just ttcFileName)
                                              (msgPrefix <++> "Building" <++> buildMsg)
                                              res ident
                     | Nothing => do log "module" 10 $ show $ msgPrefix <++> "Skipping" <++> buildMsg
                                     pure [] -- skipped it
                   if isNil errs
                      then
                        do ns <- ctxtPathToNS sourceFileName
                           makeBuildDirectory ns
                           traverse_
                              (\cg =>
                                  do Just cgdata <- getCG cg
                                          | Nothing =>
                                              coreLift $ putStrLn $ "No incremental code generator for " ++ show cg
                                     Just res <- incCompile cgdata sourceFileName
                                          | Nothing => pure ()
                                     setIncData cg res)
                              (incrementalCGs !getSession)

                           -- Keep the recorded hash tied to the text we elaborated.
                           defs <- get Ctxt
                           sourceHash <- hashFileWith defs.options.hashFn sourceFileName
                           Right current <- coreLift (readFile sourceFileName)
                             | Left err => throw (FileErr sourceFileName err)
                           unless (current == res) $
                             throw (GenericMsg EmptyFC ("Source changed during build: " ++ sourceFileName))
                           writeTTCWithSourceHash !(get Syn) sourceHash ttcFileName
                           ttmFileName <- getTTCFileName sourceFileName "ttm"
                           writeToTTM ttmFileName
                           pure []
                      else do pure errs)
               (\err => pure [err])

export
process : {auto c : Ref Ctxt Defs} ->
          {auto m : Ref MD Metadata} ->
          {auto u : Ref UST UState} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          (msgPrefix : Doc IdrisAnn) ->
          (buildMsg : Doc IdrisAnn) ->
          FileName ->
          (moduleIdent : ModuleIdent) ->
          Core (List Error)
process = processFile True

export
processQuiet : {auto c : Ref Ctxt Defs} ->
          {auto m : Ref MD Metadata} ->
          {auto u : Ref UST UState} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          FileName ->
          (moduleIdent : ModuleIdent) ->
          Core (List Error)
processQuiet = processFile False (pretty0 "") (pretty0 "")
