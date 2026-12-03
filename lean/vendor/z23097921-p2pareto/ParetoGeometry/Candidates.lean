import ParetoGeometry.Cost

namespace ParetoGeometry
universe u v

structure CandidateContext (A : Type u) (C : Type v) where
  valid : A → Prop
  defined : A → Prop
  goal : A → Prop
  cost : A → C

def CandidateContext.Feasible (D : CandidateContext A C) (a : A) : Prop :=
  D.valid a ∧ D.defined a ∧ D.goal a

/-- This proof type has no `incomplete` or status-only constructor. -/
structure CatalogCoverage (valid : A → Prop) (catalog : List A) : Prop where
  sound : ∀ a, a ∈ catalog → valid a
  complete : ∀ a, valid a → a ∈ catalog

theorem covered_mem_iff (valid : A → Prop) (xs : List A)
    (h : CatalogCoverage valid xs) (a : A) : a ∈ xs ↔ valid a :=
  ⟨h.sound a, h.complete a⟩

/-- Historical witnesses are separate from their scalar/vector cost projection. -/
structure CandidateWithReceipt (A : Type u) (Receipt : A → Type v) where
  candidate : A
  receipt : Receipt candidate

end ParetoGeometry
