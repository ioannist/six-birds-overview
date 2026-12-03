import QuotientAtlas.Markov.Partition

/-!
# QuotientAtlas.Markov.Lumpability

Strong lumpability as source-block constancy of exact target-block masses.
-/

namespace QuotientAtlas.Markov

universe u v w

variable {State : Type} {Block : Type} {Weight : Type}
variable [DecidableEq Block]

/-- Exact source-block constancy of all target-block probabilities. -/
def StrongLumpable (D : BlockKernelData State Block Weight) : Prop :=
  ∀ ⦃i j : State⦄, D.block i = D.block j →
    ∀ b : Block, D.mass i b = D.mass j b

/-- Zero structural defect has exactly the same equality content; quantitative
maxima are kept in the exact rational evaluator. -/
def StructuralDefectZero (D : BlockKernelData State Block Weight) : Prop :=
  ∀ ⦃i j : State⦄, D.block i = D.block j →
    ∀ b : Block, D.mass i b = D.mass j b

/-- Structural zero defect and strong lumpability are definitionally the same
finite condition. -/
theorem structuralDefectZero_iff_strongLumpable
    (D : BlockKernelData State Block Weight) :
    StructuralDefectZero D ↔ StrongLumpable D := by
  rfl

/-- A reached quotient kernel together with normalization and the stochastic
commuting square, expressed at block-row level. -/
structure QuotientKernelWitness
    (D : BlockKernelData State Block Weight) where
  row : Block → Block → Weight
  normalized : ∀ a, D.Normalized (row a)
  commutes : ∀ i b, D.mass i b = row (D.block i) b

/-- A quotient-kernel witness forces block-transition equality. -/
theorem strongLumpable_of_quotientKernel
    (D : BlockKernelData State Block Weight)
    (K : QuotientKernelWitness D) : StrongLumpable D := by
  intro i j hij b
  calc
    D.mass i b = K.row (D.block i) b := K.commutes i b
    _ = K.row (D.block j) b := by rw [hij]
    _ = D.mass j b := (K.commutes j b).symm

/-- Strong lumpability constructs the unique reached quotient row by choosing
one representative per reached block. -/
noncomputable def quotientKernelOfStrong
    (D : BlockKernelData State Block Weight)
    (h : StrongLumpable D) : QuotientKernelWitness D := by
  classical
  let rep : Block → State := fun b => Classical.choose (D.blockSurjective b)
  have hrep : ∀ b, D.block (rep b) = b := fun b =>
    Classical.choose_spec (D.blockSurjective b)
  refine {
    row := fun a => D.mass (rep a)
    normalized := fun a => D.normalized (rep a)
    commutes := ?_
  }
  intro i b
  exact h (show D.block i = D.block (rep (D.block i)) by
    symm
    exact hrep (D.block i)) b

/-- The block-equality, quotient-kernel-existence, and commuting-square views
of strong lumpability coincide. -/
theorem strongLumpable_iff_quotientKernelExists
    (D : BlockKernelData State Block Weight) :
    StrongLumpable D ↔ Nonempty (QuotientKernelWitness D) := by
  constructor
  · intro h
    exact ⟨quotientKernelOfStrong D h⟩
  · rintro ⟨K⟩
    exact strongLumpable_of_quotientKernel D K

/-- Quotient rows are unique on reached blocks. -/
theorem quotientKernel_unique
    (D : BlockKernelData State Block Weight)
    (K L : QuotientKernelWitness D) : K.row = L.row := by
  funext a b
  obtain ⟨i, hi⟩ := D.blockSurjective a
  calc
    K.row a b = D.mass i b := by rw [← hi]; exact (K.commutes i b).symm
    _ = L.row a b := by rw [← hi]; exact L.commutes i b

/-- QAT-T4, abstract block-kernel face. -/
theorem QAT_T4_strong_lumpability_normal_form
    (D : BlockKernelData State Block Weight) :
    StructuralDefectZero D ↔
      StrongLumpable D ∧ Nonempty (QuotientKernelWitness D) := by
  constructor
  · intro h
    have hs : StrongLumpable D :=
      (structuralDefectZero_iff_strongLumpable D).mp h
    exact ⟨hs, (strongLumpable_iff_quotientKernelExists D).mp hs⟩
  · rintro ⟨hs, _⟩
    exact (structuralDefectZero_iff_strongLumpable D).mpr hs

end QuotientAtlas.Markov
