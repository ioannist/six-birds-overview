import ParetoGeometry.Basic

namespace ParetoGeometry
universe u

/-- Explicit partial order. Algorithms additionally require a decision procedure. -/
structure CostOrder (C : Type u) where
  le : C → C → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b

namespace CostOrder

def Strict (O : CostOrder C) (a b : C) : Prop := O.le a b ∧ ¬ O.le b a

def Incomparable (O : CostOrder C) (a b : C) : Prop :=
  ¬ O.le a b ∧ ¬ O.le b a

theorem strict_irrefl (O : CostOrder C) (a : C) : ¬ O.Strict a a := by
  intro h
  exact h.2 (O.refl a)

end CostOrder

/-- Isotonicity is explicit; no strict monotonicity or commutativity is presumed. -/
structure CostAlgebra (C : Type u) extends CostOrder C where
  unit : C
  combine : C → C → C
  unit_left : ∀ a, combine unit a = a
  unit_right : ∀ a, combine a unit = a
  associative : ∀ a b c, combine (combine a b) c = combine a (combine b c)
  isotone : ∀ {a b c d}, le a b → le c d → le (combine a c) (combine b d)

abbrev NatProfile (n : Nat) := Fin n → Nat

def natProfileOrder (n : Nat) : CostOrder (NatProfile n) where
  le := fun a b => ∀ i, a i ≤ b i
  refl := fun a i => Nat.le_refl (a i)
  trans := fun hab hbc i => Nat.le_trans (hab i) (hbc i)
  antisymm := fun hab hba => funext (fun i => Nat.le_antisymm (hab i) (hba i))

def natProfileAdd (n : Nat) : CostAlgebra (NatProfile n) where
  toCostOrder := natProfileOrder n
  unit := fun _ => 0
  combine := fun a b i => a i + b i
  unit_left := by intro a; funext i; exact Nat.zero_add (a i)
  unit_right := by intro a; funext i; exact Nat.add_zero (a i)
  associative := by intro a b c; funext i; exact Nat.add_assoc (a i) (b i) (c i)
  isotone := fun hab hcd i => Nat.add_le_add (hab i) (hcd i)

end ParetoGeometry
