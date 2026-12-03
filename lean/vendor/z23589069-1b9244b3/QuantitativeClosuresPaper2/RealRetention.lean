import QuantitativeClosuresPaper2.Retention
noncomputable section
namespace QuantitativeClosuresPaper2.Retention
open QuantitativeClosures.Completion.Unbounded
open scoped NNReal
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem real_correlation_late (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (hP : IsSelfAdjoint P) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ))
    (a : ℝ) (ha : a<1) (hc : ‖P*U.operators t0*P-P‖≤a)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) (t : ℝ≥0) (ht : t0≤t) :
    (1-a)^((t:ℝ)/(t0:ℝ)) ≤ inner ℝ f (U.operators t f) := by
  have hb := retained_correlation (U.operators t0) P hP a hc f hf hPf
  have hh := supplied_correlation_power U.complexify (complexGraph L)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)
    (real_complex_generator_graph U L hg) (realEmbed f) (by rwa [realEmbed_norm]) t0 t h0 ht
  change (complexInner (realEmbed f) (extendOperator (U.operators t0) (realEmbed f))).re^((t:ℝ)/(t0:ℝ))≤
    (complexInner (realEmbed f) (extendOperator (U.operators t) (realEmbed f))).re at hh
  rw [extendOperator_real,extendOperator_real] at hh
  simp only [complexInner,realEmbed,realPart_mk,imagPart_mk,inner_zero_right,add_zero,Complex.ofReal_re] at hh
  exact (Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)).trans hh

theorem real_correlation_early (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (hP : IsSelfAdjoint P) (t0 : ℝ≥0) (a : ℝ)
    (hc : ‖P*U.operators t0*P-P‖≤a)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) (t : ℝ≥0) (ht : t≤t0) :
    1-a ≤ inner ℝ f (U.operators t f) := by
  have hh := supplied_correlation_antitone U.complexify (complexGraph L)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)
    (real_complex_generator_graph U L hg) (realEmbed f) t t0 ht
  change (complexInner (realEmbed f) (extendOperator (U.operators t0) (realEmbed f))).re≤
    (complexInner (realEmbed f) (extendOperator (U.operators t) (realEmbed f))).re at hh
  rw [extendOperator_real,extendOperator_real] at hh
  simp only [complexInner,realEmbed,realPart_mk,imagPart_mk,inner_zero_right,add_zero,Complex.ofReal_re] at hh
  exact (retained_correlation (U.operators t0) P hP a hc f hf hPf).trans hh

theorem real_norm_power [Nontrivial H] (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (t : ℝ≥0) :
    ‖U.operators t‖=‖U.operators t0‖^((t:ℝ)/(t0:ℝ)) := by
  rw [original_real_semigroup_norm_gap U L hL hp hg t,
    original_real_semigroup_norm_gap U L hL hp hg t0,← Real.exp_mul]
  congr 1; field_simp

theorem real_norm_all_time (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (hi : IsIdempotentElem P) (hP : IsSelfAdjoint P)
    (hr : ∃ g∈P.range,g≠0) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (a : ℝ) (ha : a<1)
    (hc : ‖P*U.operators t0*P-P‖≤a) (t : ℝ≥0) :
    (1-a)^((t:ℝ)/(t0:ℝ))≤‖U.operators t‖ := by
  obtain ⟨g,⟨v,hv⟩,hgn⟩ := hr
  have hPg : P g=g := by
    rw [← hv]
    have hh := congrArg (fun T : H →L[ℝ] H => T v) hi
    exact hh
  let f := ‖g‖⁻¹ • g
  have hf : ‖f‖=1 := by
    simp only [f,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgn)
  have hPf : P f=f := by simp only [f,map_smul,hPg]
  have hfn : f≠0 := by intro hz; simp [hz] at hf
  letI : Nontrivial H := nontrivial_of_ne f 0 hfn
  have hh := re_inner_le_norm (𝕜:=ℝ) f (U.operators t0 f)
  rw [hf,one_mul] at hh
  have hb := (retained_correlation (U.operators t0) P hP a hc f hf hPf).trans
    (hh.trans (by simpa only [hf,mul_one] using (U.operators t0).le_opNorm f))
  rw [real_norm_power U L hL hp hg t0 h0 t]
  exact Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)

theorem real_erasure_time (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (hi : IsIdempotentElem P) (hP : IsSelfAdjoint P)
    (hr : ∃ g∈P.range,g≠0) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ))
    (a : ℝ) (ha0 : 0<a) (ha1 : a<1) (hc : ‖P*U.operators t0*P-P‖≤a)
    (q : ℝ) (hq : 0<q) (t : ℝ≥0) (he : ‖U.operators t‖≤q) :
    (t0:ℝ)*Real.log q/Real.log (1-a)≤(t:ℝ) :=
  clock_from_power t0 t h0 a ha0 ha1 q hq
    ((real_norm_all_time U L hL hp hg P hi hP hr t0 h0 a ha1 hc t).trans he)
end QuantitativeClosuresPaper2.Retention
