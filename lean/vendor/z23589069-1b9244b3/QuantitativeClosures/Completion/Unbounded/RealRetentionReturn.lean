import QuantitativeClosures.Completion.Unbounded.ErasureReturn
import QuantitativeClosures.Completion.Unbounded.RealRootFactors
import QuantitativeClosures.Completion.Unbounded.RealSuppliedDynamics
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem real_closure_norm_extension (U : RealStrongSemigroup H) (P : H →L[ℝ] H)
    (t : ℝ≥0) : ‖U.complexify.operators t-extendOperator P‖=‖U.operators t-P‖ := by
  have he : extendOperator (U.operators t-P)=U.complexify.operators t-extendOperator P := by
    change extendOperatorRingHom (U.operators t-P)=_
    exact map_sub extendOperatorRingHom _ _
  rw [← he,extendOperator_norm]

/-- Exact original REAL retained-unit all-time return, without a form-domain hypothesis. -/
theorem real_closure_retention_all_time (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (f : H) (hf : ‖f‖=1) (hPf : P f=f)
    (t : ℝ≥0) (ht : t0≤t) :
    (1-eta)^((t:ℝ)/(t0:ℝ))≤ inner ℝ f (U.operators t f) := by
  have hfc : ‖realEmbed f‖=1 := by rwa [realEmbed_norm]
  have hpc : extendOperator P (realEmbed f)=realEmbed f := by rw [extendOperator_real,hPf]
  have hcc : ‖U.complexify.operators t0-extendOperator P‖≤eta := by rwa [real_closure_norm_extension]
  have hh := closure_retention_all_time U.complexify (complexGraph L)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)
    (real_complex_generator_graph U L hg) (extendOperator P) t0 h0 eta he hcc (realEmbed f) hfc hpc t ht
  change (1-eta)^((t:ℝ)/(t0:ℝ))≤(complexInner (realEmbed f) (extendOperator (U.operators t) (realEmbed f))).re at hh
  rw [extendOperator_real] at hh
  simpa [complexInner,realEmbed] using hh

theorem real_closure_retention_early (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (t0 : ℝ≥0) (eta : ℝ) (hc : ‖U.operators t0-P‖≤eta)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) (t : ℝ≥0) (ht : t≤t0) :
    1-eta≤ inner ℝ f (U.operators t f) := by
  have hfc : ‖realEmbed f‖=1 := by rwa [realEmbed_norm]
  have hpc : extendOperator P (realEmbed f)=realEmbed f := by rw [extendOperator_real,hPf]
  have hcc : ‖U.complexify.operators t0-extendOperator P‖≤eta := by rwa [real_closure_norm_extension]
  have hh := closure_retention_early U.complexify (complexGraph L)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)
    (real_complex_generator_graph U L hg) (extendOperator P) t0 eta hcc (realEmbed f) hfc hpc t ht
  change 1-eta≤(complexInner (realEmbed f) (extendOperator (U.operators t) (realEmbed f))).re at hh
  rw [extendOperator_real] at hh
  simpa [complexInner,realEmbed] using hh

/-- Original REAL nonzero-range erasure clock, with exact original norms. -/
theorem real_closure_erasure_time (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (hi : IsIdempotentElem P) (hr : ∃ g∈P.range, g≠0)
    (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (q : ℝ) (hq0 : 0<q) (hq1 : q<1-eta)
    (t : ℝ≥0) (hcq : ‖U.operators t‖≤q) :
    (t0:ℝ)*Real.log q/Real.log (1-eta)≤(t:ℝ) := by
  have hic : IsIdempotentElem (extendOperator P) := by
    change extendOperatorRingHom P*extendOperatorRingHom P=extendOperatorRingHom P
    rw [← map_mul extendOperatorRingHom]
    exact congrArg extendOperator hi
  have hrc : ∃ g∈(extendOperator P).range, g≠0 := by
    obtain ⟨g,⟨v,hv⟩,hg⟩ := hr
    refine ⟨realEmbed g,⟨realEmbed v,?_⟩,?_⟩
    · change extendOperator P (realEmbed v)=realEmbed g
      rw [extendOperator_real]
      exact congrArg realEmbed hv
    · intro he
      exact hg (congrArg realPart he)
  have hcc : ‖U.complexify.operators t0-extendOperator P‖≤eta := by rwa [real_closure_norm_extension]
  have hcqc : ‖U.complexify.operators t‖≤q := by
    change ‖extendOperator (U.operators t)‖≤q
    rwa [extendOperator_norm]
  exact closure_erasure_time U.complexify (complexGraph L) (complexGraph_selfAdjoint L hL)
    (complexGraph_positive L hp) (real_complex_generator_graph U L hg) (extendOperator P) hic hrc
    t0 h0 eta he0 he1 hcc q hq0 hq1 t hcqc
end QuantitativeClosures.Completion.Unbounded
