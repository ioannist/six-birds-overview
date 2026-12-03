import QuotientAtlas.Core.Quotient

/-!
# QuotientAtlas.Core.Refinement

Fine-to-coarse order, common refinement, and common coarsening.
-/

namespace QuotientAtlas

/-- Two lenses present the same equivalence classes. -/
def SameKernel {X Q₁ Q₂ : Type} (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) : Prop :=
  ∀ x y : X, q₁ x = q₁ y ↔ q₂ x = q₂ y

/-- Compatibility name for equality of observational kernels. -/
abbrev KernelEquivalent := @SameKernel
/-- A genuine merge identifies a pair still distinguished by the finer lens. -/
def GenuineMerge {X Q₁ Q₂ : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂) : Prop :=
  ∃ x y : X, coarse x = coarse y ∧ fine x ≠ fine y

/-- The factor-map and kernel-inclusion definitions of fine-to-coarse agree. -/
theorem coarsens_iff_kernel_inclusion {X Q₁ Q₂ : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂) :
    Coarsens fine coarse ↔ KernelRefines fine coarse :=
  LessMore.coarsens_iff_kernelRefines fine coarse

/-- Compatibility spelling matching Paper 1's theorem name. -/
theorem coarsens_iff_kernelRefines {X Q₁ Q₂ : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂) :
    Coarsens fine coarse ↔ KernelRefines fine coarse :=
  coarsens_iff_kernel_inclusion fine coarse

/-- Compatibility name: `Refines fine coarse` follows the frozen fine-to-coarse orientation. -/
abbrev Refines := @Coarsens
/-- Compatibility name for inclusion of observational kernels. -/
abbrev KernelIncluded := @KernelRefines
/-- Refinement by a factor map is exactly inclusion of kernel relations. -/
theorem refines_iff_kernelIncluded {X Q₁ Q₂ : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂) :
    Refines fine coarse ↔ KernelIncluded fine coarse :=
  coarsens_iff_kernel_inclusion fine coarse

/-- Refinement is reflexive. -/
theorem refines_refl {X Q : Type} (q : Lens X Q) : Refines q q :=
  LessMore.coarsens_refl q

/-- Refinements compose. -/
theorem refines_trans {X Q₁ Q₂ Q₃ : Type}
    (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) (q₃ : Lens X Q₃) :
    Refines q₁ q₂ → Refines q₂ q₃ → Refines q₁ q₃ :=
  LessMore.coarsens_trans q₁ q₂ q₃

/-- Compatibility spelling of reflexivity. -/
theorem refinement_refl {X Q : Type} (q : Lens X Q) : Refines q q :=
  refines_refl q

/-- Compatibility spelling of transitivity. -/
theorem refinement_trans {X Q₁ Q₂ Q₃ : Type}
    (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) (q₃ : Lens X Q₃) :
    Refines q₁ q₂ → Refines q₂ q₃ → Refines q₁ q₃ :=
  refines_trans q₁ q₂ q₃

/-- Mutual coarsening is exactly equality of kernel relations. -/
theorem mutual_coarsening_iff_sameKernel {X Q₁ Q₂ : Type}
    (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) :
    (Coarsens q₁ q₂ ∧ Coarsens q₂ q₁) ↔ SameKernel q₁ q₂ := by
  constructor
  · rintro ⟨h₁₂, h₂₁⟩ x y
    have hk₁₂ := LessMore.coarsens_implies_kernelRefines q₁ q₂ h₁₂
    have hk₂₁ := LessMore.coarsens_implies_kernelRefines q₂ q₁ h₂₁
    exact ⟨hk₁₂ x y, hk₂₁ x y⟩
  · intro h
    constructor
    · apply LessMore.kernelRefines_implies_coarsens
      intro x y hxy
      exact (h x y).1 hxy
    · apply LessMore.kernelRefines_implies_coarsens
      intro x y hxy
      exact (h x y).2 hxy

/-- The pair lens refines the left lens. -/
theorem pairLens_refines_left {X Q₁ Q₂ : Type}
    (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) :
    Coarsens (pairLens q₁ q₂) q₁ := by
  apply LessMore.kernelRefines_implies_coarsens
  intro x y h
  exact congrArg Prod.fst h

/-- The pair lens refines the right lens. -/
theorem pairLens_refines_right {X Q₁ Q₂ : Type}
    (q₁ : Lens X Q₁) (q₂ : Lens X Q₂) :
    Coarsens (pairLens q₁ q₂) q₂ := by
  apply LessMore.kernelRefines_implies_coarsens
  intro x y h
  exact congrArg Prod.snd h

/-- Universal property of the pair-map common refinement. -/
theorem pairLens_universal {X Q Q₁ Q₂ : Type}
    (r : Lens X Q) (q₁ : Lens X Q₁) (q₂ : Lens X Q₂)
    (h₁ : Coarsens r q₁) (h₂ : Coarsens r q₂) :
    Coarsens r (pairLens q₁ q₂) := by
  have hk₁ := LessMore.coarsens_implies_kernelRefines r q₁ h₁
  have hk₂ := LessMore.coarsens_implies_kernelRefines r q₂ h₂
  apply LessMore.kernelRefines_implies_coarsens
  intro x y hxy
  exact Prod.ext (hk₁ x y hxy) (hk₂ x y hxy)

/-- Quotient type of the least common coarsening of two setoid quotients. -/
abbrev CommonCoarseningQuotient {X : Type} (R S : Setoid X) :=
  Quotient (commonCoarseningSetoid R S)

/-- QAT-T1 relation-order core. -/
theorem QAT_T1_refinement_core {X Q Q₁ Q₂ : Type}
    (r : Lens X Q) (q₁ : Lens X Q₁) (q₂ : Lens X Q₂)
    (h₁ : Coarsens r q₁) (h₂ : Coarsens r q₂) :
    Coarsens (pairLens q₁ q₂) q₁ ∧
      Coarsens (pairLens q₁ q₂) q₂ ∧
      Coarsens r (pairLens q₁ q₂) := by
  exact ⟨pairLens_refines_left q₁ q₂,
    pairLens_refines_right q₁ q₂,
    pairLens_universal r q₁ q₂ h₁ h₂⟩

end QuotientAtlas
