module Core.RewriteCheck

import Core.TT
import Data.List

%default covering

-- First-order applicative terms. Using binary application keeps partial
-- application overlaps visible to the critical-pair check.
public export
data RewriteTerm
  = Variable Nat
  | Symbol Bool Name
  | Literal Constant
  | Apply RewriteTerm RewriteTerm

export
Eq RewriteTerm where
  Variable x == Variable y = x == y
  Symbol f x == Symbol g y = f == g && x == y
  Literal x == Literal y = x == y
  Apply f x == Apply g y = f == g && x == y
  _ == _ = False

public export
record AlgebraicRule where
  constructor MkAlgebraicRule
  ruleName : Name
  left : RewriteTerm
  right : RewriteTerm

export
algebraicTerm : Term vars -> Maybe RewriteTerm
algebraicTerm (Local _ _ idx _) = Just (Variable idx)
algebraicTerm (Ref _ Func n) = Just (Symbol True n)
algebraicTerm (Ref _ (DataCon {}) n) = Just (Symbol False n)
algebraicTerm (Ref _ (TyCon {}) n) = Just (Symbol False n)
algebraicTerm (PrimVal _ c) = Just (Literal c)
algebraicTerm (App _ f x) =
  case getFn f of
    Ref {} => Apply <$> algebraicTerm f <*> algebraicTerm x
    _ => Nothing
algebraicTerm _ = Nothing

variables : RewriteTerm -> List Nat
variables (Variable i) = [i]
variables (Apply f x) = variables f ++ variables x
variables _ = []

export
matchesAllArguments : Nat -> RewriteTerm -> Bool
matchesAllArguments count term = go count
  where
    go : Nat -> Bool
    go Z = True
    go (S i) = (i `elem` variables term) && go i

export
symbols : RewriteTerm -> List Name
symbols (Symbol _ n) = [n]
symbols (Apply f x) = symbols f ++ symbols x
symbols _ = []

-- Lexicographic path ordering with a single binary application symbol.
-- Function symbols outrank constructors. The subterm property and lexicographic
-- extension give a strict order preserved by contexts and substitutions.
decreases : RewriteTerm -> RewriteTerm -> Bool
decreases (Apply f x) term =
  f == term || x == term || decreases f term || decreases x term ||
  case term of
    Apply g y => decreases (Apply f x) g && decreases (Apply f x) y &&
                 (decreases f g || (f == g && decreases x y))
    _ => False
decreases (Symbol True _) (Symbol False _) = True
decreases _ _ = False

export
checkRule : AlgebraicRule -> Maybe String
checkRule rule =
  let lhsVars = variables rule.left in
      if length lhsVars /= length (nub lhsVars)
         then Just "left-hand variables must occur once"
         else if not (all (`elem` lhsVars) (variables rule.right))
                 then Just "a right-hand variable is missing from the left"
                 else if decreases rule.left rule.right
                         then Nothing
                         else Just "the right-hand side does not strictly decrease"

Substitution : Type
Substitution = List (Nat, RewriteTerm)

substitute : Substitution -> RewriteTerm -> RewriteTerm
substitute subst term@(Variable idx) =
  case lookup idx subst of
    Nothing => term
    Just value => substitute subst value
substitute subst (Apply f x) = Apply (substitute subst f) (substitute subst x)
substitute _ term = term

unifyTerms : Substitution -> List (RewriteTerm, RewriteTerm) -> Maybe Substitution
unifyTerms subst [] = Just subst
unifyTerms subst ((left, right) :: rest) =
  let l = substitute subst left
      r = substitute subst right in
      if l == r then unifyTerms subst rest else
        case (l, r) of
          (Variable i, _) =>
            if i `elem` variables r then Nothing
            else unifyTerms ((i, r) :: subst) rest
          (_, Variable i) =>
            if i `elem` variables l then Nothing
            else unifyTerms ((i, l) :: subst) rest
          (Apply f x, Apply g y) => unifyTerms subst ((f, g) :: (x, y) :: rest)
          _ => Nothing

rename : Nat -> RewriteTerm -> RewriteTerm
rename offset (Variable i) = Variable (2 * i + offset)
rename offset (Apply f x) = Apply (rename offset f) (rename offset x)
rename _ term = term

positions : RewriteTerm -> List (RewriteTerm, RewriteTerm -> RewriteTerm)
positions (Variable _) = []
positions term@(Apply f x) =
  (term, id) ::
  (map (\(sub, plug) => (sub, \v => Apply (plug v) x)) (positions f) ++
   map (\(sub, plug) => (sub, \v => Apply f (plug v))) (positions x))
positions term = [(term, id)]

criticalPairs : AlgebraicRule -> AlgebraicRule -> List (RewriteTerm, RewriteTerm)
criticalPairs outer inner =
  mapMaybe overlap (positions (rename 0 outer.left))
  where
    overlap : (RewriteTerm, RewriteTerm -> RewriteTerm) ->
              Maybe (RewriteTerm, RewriteTerm)
    overlap (sub, plug) = do
      unifier <- unifyTerms [] [(sub, rename 1 inner.left)]
      pure (substitute unifier (rename 0 outer.right),
            substitute unifier (plug (rename 1 inner.right)))

-- Matching is one-way. The target's variables remain rigid.
matchTerm : Substitution -> RewriteTerm -> RewriteTerm -> Maybe Substitution
matchTerm subst (Variable i) target =
  case lookup i subst of
    Nothing => Just ((i, target) :: subst)
    Just previous => if target == previous then Just subst else Nothing
matchTerm subst (Apply f x) (Apply g y) =
  do matched <- matchTerm subst f g
     matchTerm matched x y
matchTerm subst lhs target = if lhs == target then Just subst else Nothing

instantiate : Substitution -> RewriteTerm -> RewriteTerm
instantiate subst term@(Variable i) = maybe term id (lookup i subst)
instantiate subst (Apply f x) = Apply (instantiate subst f) (instantiate subst x)
instantiate _ term = term

step : List AlgebraicRule -> RewriteTerm -> Maybe RewriteTerm
step rules term =
  case firstApplicable rules of
    Just result => Just result
    Nothing => case term of
      Apply f x => case step rules f of
        Just f' => Just (Apply f' x)
        Nothing => Apply f <$> step rules x
      _ => Nothing
  where
    firstApplicable : List AlgebraicRule -> Maybe RewriteTerm
    firstApplicable [] = Nothing
    firstApplicable (rule :: rest) =
      case matchTerm [] rule.left term of
        Just subst => Just (instantiate subst rule.right)
        Nothing => firstApplicable rest

normalForm : Nat -> List AlgebraicRule -> RewriteTerm -> Maybe RewriteTerm
normalForm fuel rules term =
  case step rules term of
    Nothing => Just term
    Just next => case fuel of
      Z => Nothing
      S rest => normalForm rest rules next

export
firstUnjoined : List AlgebraicRule -> Maybe (Name, Name)
firstUnjoined rules = findPair rules
  where
    joins : (RewriteTerm, RewriteTerm) -> Bool
    joins (l, r) = l == r ||
      case (normalForm 128 rules l, normalForm 128 rules r) of
        (Just l', Just r') => l' == r'
        _ => False

    findPair : List AlgebraicRule -> Maybe (Name, Name)
    findPair [] = Nothing
    findPair (outer :: rest) =
      case find (any (not . joins) . criticalPairs outer) rules of
        Just inner => Just (outer.ruleName, inner.ruleName)
        Nothing => findPair rest
