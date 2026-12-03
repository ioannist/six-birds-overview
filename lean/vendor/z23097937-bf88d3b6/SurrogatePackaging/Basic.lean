import Std

/-! Finite substrate retained from Phase 0. Mathematical Phase-1 objects live in Graded and Morphisms. -/
namespace SurrogatePackaging

structure FiniteCarrier where
  size : Nat
  deriving Repr, DecidableEq

abbrev FiniteCarrier.Points (C : FiniteCarrier) := Fin C.size

structure FiniteEnumeration (X : Type) where
  entries : List X
  nodup : entries.Nodup
  complete : ∀ x : X, x ∈ entries

abbrev ExplicitEquality (X : Type) := DecidableEq X
abbrev Scale := {r : Rat // 0 ≤ r}

/-- Empty carriers require no chosen point. -/
def emptyCarrier : FiniteCarrier := ⟨0⟩

/-- Source-level finite-substrate check, not an SPT theorem-family result. -/
theorem emptyCarrier_has_no_point (x : emptyCarrier.Points) : False :=
  Nat.not_lt_zero x.val x.isLt

def singletonCarrier : FiniteCarrier := ⟨1⟩
def singletonPoint : singletonCarrier.Points := ⟨0, by decide⟩

end SurrogatePackaging
