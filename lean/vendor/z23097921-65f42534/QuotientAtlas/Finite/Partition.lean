import QuotientAtlas.Core.AccessStatus

/-!
# QuotientAtlas.Finite.Partition

Executable finite partition presentation.  Canonical restricted-growth-string
normalization is performed by the exact Python evaluator; this Lean structure
stores the corresponding finite label map and supplies the abstract-lens
adapter used by the proofs.
-/

namespace QuotientAtlas

/-- An executable partition of `Fin n`, represented by finite labels. -/
structure FinitePartition (n k : Nat) where
  label : Fin n → Fin k

namespace FinitePartition

/-- Every executable partition is an abstract lens. -/
def toLens {n k : Nat} (p : FinitePartition n k) : Lens (Fin n) (Fin k) :=
  p.label

/-- Decidable same-block relation. -/
def SameBlock {n k : Nat} (p : FinitePartition n k) (x y : Fin n) : Prop :=
  p.label x = p.label y

instance {n k : Nat} (p : FinitePartition n k) (x y : Fin n) :
    Decidable (SameBlock p x y) :=
  inferInstanceAs (Decidable (p.label x = p.label y))

/-- The executable same-block relation is exactly the abstract kernel. -/
theorem sameBlock_iff_kernel {n k : Nat} (p : FinitePartition n k)
    (x y : Fin n) :
    SameBlock p x y ↔ KernelRel p.toLens x y := by
  rfl

/-- Pairing executable partitions realizes the abstract pair lens without
choosing an arithmetic encoding of the product labels. -/
def pairLens {n k₁ k₂ : Nat} (p : FinitePartition n k₁)
    (q : FinitePartition n k₂) : Lens (Fin n) (Fin k₁ × Fin k₂) :=
  QuotientAtlas.pairLens p.toLens q.toLens

@[simp] theorem pairLens_apply {n k₁ k₂ : Nat} (p : FinitePartition n k₁)
    (q : FinitePartition n k₂) (x : Fin n) :
    pairLens p q x = (p.label x, q.label x) := by
  rfl

end FinitePartition

end QuotientAtlas
