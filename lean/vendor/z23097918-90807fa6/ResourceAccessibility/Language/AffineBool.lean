import ResourceAccessibility.Language.Model

namespace ResourceAccessibility.Language.AffineBool

abbrev Input := Bool × Bool

structure Code where
  constant : Bool
  first : Bool
  second : Bool
  deriving Repr, DecidableEq, BEq

def eval (p : Code) (x : Input) : Bool :=
  Bool.xor p.constant
    (Bool.xor (p.first && x.1) (p.second && x.2))

def targetAnd (x : Input) : Bool := x.1 && x.2

def parity4 (f : Input → Bool) : Bool :=
  Bool.xor (f (false, false))
    (Bool.xor (f (false, true))
      (Bool.xor (f (true, false)) (f (true, true))))

theorem affine_parity_even (p : Code) : parity4 (eval p) = false := by
  cases p with
  | mk c a b => cases c <;> cases a <;> cases b <;> rfl

theorem and_parity_odd : parity4 targetAnd = true := by
  rfl

theorem no_affine_code_computes_and (p : Code) :
    ¬ (∀ x : Input, eval p x = targetAnd x) := by
  intro h
  have hfun : eval p = targetAnd := funext h
  have hpar : parity4 (eval p) = parity4 targetAnd := congrArg parity4 hfun
  rw [affine_parity_even p, and_parity_odd] at hpar
  cases hpar

end ResourceAccessibility.Language.AffineBool
