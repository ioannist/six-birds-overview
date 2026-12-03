import ResourceAccessibility.Semantic.Problem

namespace ResourceAccessibility.Semantic

/-- A complete duplicate-free finite enumeration. -/
structure FiniteEnumeration (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x : α, x ∈ elems

/-- The empty source has one factor without requiring an inhabitant of the target. -/
private theorem reached_false {X Q Y : Type} (hX : IsEmpty X)
    (p : DescentProblem X Q Y) (q : Reached p) : False := by
  exact q.property.elim (fun x _ => hX.false x)

def emptyFactor {X Q Y : Type} {hX : IsEmpty X} (p : DescentProblem X Q Y) : PublicFactor p :=
  fun q => by
    exact (reached_false hX p q).elim

theorem emptyFactor_correct {X Q Y : Type} {hX : IsEmpty X}
    (p : DescentProblem X Q Y) : Correct p (emptyFactor (hX := hX) p) := by
  intro x
  exact (hX.false x).elim

theorem emptyFactor_unique {X Q Y : Type} {hX : IsEmpty X}
    (p : DescentProblem X Q Y) (f : PublicFactor p) :
    f = emptyFactor (hX := hX) p := by
  funext q
  exact (reached_false hX p q).elim

theorem empty_source_factors {X Q Y : Type} {hX : IsEmpty X}
    (p : DescentProblem X Q Y) : Factors p := by
  exact ⟨emptyFactor (hX := hX) p, emptyFactor_correct (hX := hX) p⟩

end ResourceAccessibility.Semantic
