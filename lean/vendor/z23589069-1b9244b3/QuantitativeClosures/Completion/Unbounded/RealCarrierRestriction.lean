import QuantitativeClosures.Completion.Unbounded.CarrierRestriction
import QuantitativeClosures.Completion.Unbounded.RealGraphSpectrumReturn
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Both coordinates of the actual pair complexification lie in the original carrier. -/
def complexCarrier (W : Submodule ℝ H) : Submodule ℂ (ComplexHilbert H) where
  carrier := {z | realPart z ∈ W ∧ imagPart z ∈ W}
  zero_mem' := ⟨W.zero_mem,W.zero_mem⟩
  add_mem' := by
    intro z w hz hw
    exact ⟨by simpa only [realPart_add] using W.add_mem hz.1 hw.1,
      by simpa only [imagPart_add] using W.add_mem hz.2 hw.2⟩
  smul_mem' := by
    intro a z hz
    exact ⟨by simpa only [realPart_smul] using W.sub_mem (W.smul_mem a.re hz.1) (W.smul_mem a.im hz.2),
      by simpa only [imagPart_smul] using W.add_mem (W.smul_mem a.im hz.1) (W.smul_mem a.re hz.2)⟩

theorem complexCarrier_closed (W : Submodule ℝ H) (hW : IsClosed (W:Set H)) :
    IsClosed (complexCarrier W:Set (ComplexHilbert H)) :=
  (hW.preimage realCoordinate.continuous).inter (hW.preimage imagCoordinate.continuous)

/-- Original real resolvent invariance, earned from U invariance through both coordinates. -/
theorem real_supplied_resolvent_preserves (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) :
    ∀ f ∈ W, resolvent L hL hp f ∈ W := by
  have hu : ∀ t z, z ∈ complexCarrier W → U.complexify.operators t z ∈ complexCarrier W := by
    intro t z hz
    exact ⟨hU t (realPart z) hz.1,hU t (imagPart z) hz.2⟩
  have hr := supplied_resolvent_preserves U.complexify (complexGraph L)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)
    (real_complex_generator_graph U L hg) (complexCarrier W) (complexCarrier_closed W hW) hu
  intro f hf
  have hh := hr (realEmbed f) (show realEmbed f ∈ complexCarrier W from ⟨hf,W.zero_mem⟩)
  rw [complexGraph_resolvent] at hh
  exact hh.1

/-- Uses the FULL positive-time filter before forming f+Lf in W. -/
theorem real_supplied_generator_preserves (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W)
    (f : L.domain) (hf : (f:H) ∈ W) : L f ∈ W := by
  have hd : ((f:H),-L f) ∈ U.generatorGraph := by rw [hg]; exact ⟨f.property,rfl⟩
  have hh : -L f ∈ W := hW.mem_of_tendsto hd
    (Filter.Eventually.of_forall (fun t => W.smul_mem (t⁻¹:ℝ)
      (W.sub_mem (hU (Real.toNNReal t) f hf) hf)))
  simpa only [neg_neg] using W.neg_mem hh

def realCarrierOperator (T : H →L[ℝ] H) (W : Submodule ℝ H)
    (hT : ∀ f ∈ W, T f ∈ W) : W →L[ℝ] W :=
  (T.comp W.subtypeL).codRestrict W (fun f => hT f f.property)

@[simp] theorem realCarrierOperator_coe (T : H →L[ℝ] H) (W : Submodule ℝ H)
    (hT : ∀ f ∈ W, T f ∈ W) (f : W) : (realCarrierOperator T W hT f:H)=T (f:H) := rfl

theorem realCarrierOperator_norm (T : H →L[ℝ] H) (W : Submodule ℝ H)
    (hT : ∀ f ∈ W, T f ∈ W) : ‖realCarrierOperator T W hT‖≤‖T‖ := by
  apply (realCarrierOperator T W hT).opNorm_le_bound (norm_nonneg T)
  intro f
  change ‖T (f:H)‖≤‖T‖*‖(f:H)‖
  exact T.le_opNorm (f:H)

theorem realCarrierOperator_injective (T : H →L[ℝ] H) (W : Submodule ℝ H)
    (hT : ∀ f ∈ W, T f ∈ W) (hi : Function.Injective T) :
    Function.Injective (realCarrierOperator T W hT) := by
  intro f g he
  apply Subtype.ext
  exact hi (congrArg Subtype.val he)

theorem realCarrierOperator_positive (T : H →L[ℝ] H) (W : Submodule ℝ H)
    (hT : ∀ f ∈ W, T f ∈ W) (hp : T.IsPositive) :
    (realCarrierOperator T W hT).IsPositive := by
  constructor
  · intro f g
    exact hp.isSelfAdjoint.isSymmetric (f:H) (g:H)
  · intro f
    change 0≤RCLike.re (inner ℝ (T (f:H)) (f:H))
    exact hp.re_inner_nonneg_left (f:H)

/-- A genuinely restricted C0 semigroup, built from structural invariant-space laws. -/
def realCarrierSemigroup (U : RealStrongSemigroup H) (W : Submodule ℝ H)
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) : RealStrongSemigroup W where
  operators t := realCarrierOperator (U.operators t) W (hU t)
  at_zero := by ext f; change U.operators 0 (f:H)=(f:H); rw [U.at_zero]; rfl
  add_time s t := by
    ext f
    change U.operators (s+t) (f:H)=U.operators s (U.operators t (f:H))
    rw [U.add_time]
    rfl
  strong_continuity f := (U.strong_continuity (f:H)).subtype_mk _

/-- Actual restricted shifted inverse; it is earned from U invariance, never supplied. -/
def realCarrierResolvent (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) : W →L[ℝ] W :=
  realCarrierOperator (resolvent L hL hp) W (real_supplied_resolvent_preserves U L hL hp hg W hW hU)

theorem realCarrierResolvent_injective (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) :
    Function.Injective (realCarrierResolvent U L hL hp hg W hW hU) :=
  realCarrierOperator_injective _ _ _ (resolvent_injective L hL hp)

/-- Original domain intersection in BOTH directions, using L-invariance first. -/
theorem realCarrierResolvent_range (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (W : Submodule ℝ H) (hW : IsClosed (W:Set H))
    (hU : ∀ t f, f ∈ W → U.operators t f ∈ W) (f : W) :
    f ∈ (realCarrierResolvent U L hL hp hg W hW hU).range ↔ (f:H) ∈ L.domain := by
  constructor
  · rintro ⟨g,rfl⟩
    exact resolvent_domain L hL hp (g:H)
  · intro hf
    have hv := real_supplied_generator_preserves U L hg W hW hU ⟨f,hf⟩ f.property
    refine ⟨⟨(f:H)+L ⟨f,hf⟩,W.add_mem f.property hv⟩,?_⟩
    apply Subtype.ext
    exact resolvent_shift L hL hp ⟨f,hf⟩

end QuantitativeClosures.Completion.Unbounded
