import QuotientAtlas.Markov.Lumpability

/-!
# QuotientAtlas.Markov.SupportRelative

Structural lumpability quantifies over every state.  Support-relative closure
checks only states charged by a declared measure.  The exact evaluator also
verifies the equivalent division-free conditional-mixture formulation.
-/

namespace QuotientAtlas.Markov

universe u v w
variable {State : Type} {Block : Type} {Weight : Type}
variable [DecidableEq Block]

/-- Equality of macro transition rows only among charged same-block states. -/
def SupportRelativeClosed
    (D : BlockKernelData State Block Weight)
    (Supported : State → Prop) : Prop :=
  ∀ ⦃i j : State⦄,
    Supported i → Supported j → D.block i = D.block j →
      ∀ b, D.mass i b = D.mass j b

/-- A measure has full state support when every state is charged. -/
def FullSupport {State : Type u} (Supported : State → Prop) : Prop :=
  ∀ i, Supported i

/-- Structural lumpability implies support-relative closure for every support. -/
theorem structural_implies_supportRelative
    (D : BlockKernelData State Block Weight)
    (h : StrongLumpable D) (Supported : State → Prop) :
    SupportRelativeClosed D Supported := by
  intro i j _ _ hij b
  exact h hij b

/-- Under full state support, support-relative closure recovers the structural
all-state condition. -/
theorem supportRelative_implies_structural_of_fullSupport
    (D : BlockKernelData State Block Weight)
    (Supported : State → Prop)
    (hfull : FullSupport Supported)
    (hrel : SupportRelativeClosed D Supported) : StrongLumpable D := by
  intro i j hij b
  exact hrel (hfull i) (hfull j) hij b

/-- QAT-T6 normal form. -/
theorem QAT_T6_structural_measure_relative_normal_form
    (D : BlockKernelData State Block Weight)
    (Supported : State → Prop) :
    StrongLumpable D → SupportRelativeClosed D Supported :=
  fun h => structural_implies_supportRelative D h Supported

/-- QAT-T6 converse under the load-bearing full-state-support hypothesis. -/
theorem QAT_T6_full_support_converse
    (D : BlockKernelData State Block Weight)
    (Supported : State → Prop)
    (hfull : FullSupport Supported) :
    SupportRelativeClosed D Supported → StrongLumpable D :=
  supportRelative_implies_structural_of_fullSupport D Supported hfull

end QuotientAtlas.Markov
