import QuantitativeClosures.Completion.Unbounded.InvariantResolvent
import QuantitativeClosures.Completion.Unbounded.InvariantOriginalDomain
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def carrierOperator (T : H →L[ℂ] H) (W : Submodule ℂ H)
    (hT : ∀ f ∈ W, T f ∈ W) : W →L[ℂ] W :=
  (T.comp W.subtypeL).codRestrict W (fun f => hT f f.property)

@[simp] theorem carrierOperator_coe (T : H →L[ℂ] H) (W : Submodule ℂ H)
    (hT : ∀ f ∈ W, T f ∈ W) (f : W) : (carrierOperator T W hT f:H)=T (f:H) := rfl

theorem carrierOperator_norm (T : H →L[ℂ] H) (W : Submodule ℂ H)
    (hT : ∀ f ∈ W, T f ∈ W) : ‖carrierOperator T W hT‖≤‖T‖ := by
  apply (carrierOperator T W hT).opNorm_le_bound (norm_nonneg T)
  intro f
  change ‖T (f:H)‖≤‖T‖*‖(f:H)‖
  exact T.le_opNorm (f:H)

theorem carrierOperator_injective (T : H →L[ℂ] H) (W : Submodule ℂ H)
    (hT : ∀ f ∈ W, T f ∈ W) (hi : Function.Injective T) :
    Function.Injective (carrierOperator T W hT) := by
  intro f g he
  apply Subtype.ext
  exact hi (congrArg Subtype.val he)

theorem carrierOperator_positive (T : H →L[ℂ] H) (W : Submodule ℂ H)
    (hT : ∀ f ∈ W, T f ∈ W) (hp : T.IsPositive) :
    (carrierOperator T W hT).IsPositive := by
  constructor
  · intro f g
    exact hp.isSelfAdjoint.isSymmetric (f:H) (g:H)
  · intro f
    change 0≤(inner ℂ (T (f:H)) (f:H)).re
    exact hp.re_inner_nonneg_left (f:H)

/-- A genuinely restricted C0 semigroup, built from structural invariant-space laws. -/
def carrierSemigroup (U : StrongSemigroup H) (W : Submodule ℂ H)
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) : StrongSemigroup W where
  operators t := carrierOperator (U.operators t) W (hU t)
  at_zero := by ext f; change U.operators 0 (f:H)=(f:H); rw [U.at_zero]; rfl
  add_time s t := by
    ext f
    change U.operators (s+t) (f:H)=U.operators s (U.operators t (f:H))
    rw [U.add_time]
    rfl
  strong_continuity f := (U.strong_continuity (f:H)).subtype_mk _

/-- Actual restricted shifted inverse; it is earned from U invariance, never supplied. -/
def carrierResolvent (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (W : Submodule ℂ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) : W →L[ℂ] W :=
  carrierOperator (resolvent L hL hp) W (supplied_resolvent_preserves U L hL hp hg W hW hU)

theorem carrierResolvent_injective (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (W : Submodule ℂ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) :
    Function.Injective (carrierResolvent U L hL hp hg W hW hU) :=
  carrierOperator_injective _ _ _ (resolvent_injective L hL hp)

/-- Original domain intersection in BOTH directions, using L-invariance first. -/
theorem carrierResolvent_range (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (W : Submodule ℂ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (f : W) :
    f ∈ (carrierResolvent U L hL hp hg W hW hU).range ↔ (f:H) ∈ L.domain := by
  constructor
  · rintro ⟨g,rfl⟩
    exact resolvent_domain L hL hp (g:H)
  · intro hf
    have hv := supplied_generator_preserves_carrier U L hg W hW hU ⟨f,hf⟩ f.property
    refine ⟨⟨(f:H)+L ⟨f,hf⟩,W.add_mem f.property hv⟩,?_⟩
    apply Subtype.ext
    exact resolvent_shift L hL hp ⟨f,hf⟩

end QuantitativeClosures.Completion.Unbounded
