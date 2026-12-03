import QuantitativeClosuresPaper2.RealRetention
noncomputable section
namespace QuantitativeClosuresPaper3.Retention
open QuantitativeClosures.Completion.Unbounded
open QuantitativeClosuresPaper2.Retention
open scoped NNReal
set_option maxHeartbeats 1000000
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]
/-- Closure supplies retention for any bounded map fixing one unit vector. -/
theorem closure_correlation (S P : H →L[𝕜] H) (eta : ℝ) (hc : ‖S-P‖≤eta)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) : 1-eta≤RCLike.re (inner 𝕜 f (S f)) := by
  have hn := (S-P).le_opNorm f
  have hh := re_inner_le_norm (𝕜:=𝕜) f ((P-S) f)
  have he : (P-S) f= -((S-P) f) := by simp only [ContinuousLinearMap.sub_apply]; abel
  have hnorm : ‖(P-S) f‖=‖(S-P) f‖ := by rw [he,norm_neg]
  rw [hnorm,hf,one_mul] at hh
  rw [hf,mul_one] at hn
  have hself : RCLike.re (inner 𝕜 f f)=1 := by rw [←norm_sq_eq_re_inner,hf]; norm_num
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,map_sub,hPf,hself] at hh
  simp only [ContinuousLinearMap.sub_apply,hPf] at hn
  linarith

section Complex
variable [InnerProductSpace ℂ H]
theorem closure_norm_all_time (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (f : H) (hf : ‖f‖=1) (hPf : P f=f)
    (t : ℝ≥0) : (1-eta)^((t:ℝ)/(t0:ℝ))≤‖U.operators t‖ := by
  have hfn : f≠0 := by intro hz; simp [hz] at hf
  letI : Nontrivial H := nontrivial_of_ne f 0 hfn
  have hb := (closure_correlation (U.operators t0) P eta hc f hf hPf).trans
    (unit_correlation_le_norm (U.operators t0) f hf)
  rw [norm_power U L hL hp hg t0 h0 t]
  exact Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)

theorem closure_erasure_time (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (f : H) (hf : ‖f‖=1) (hPf : P f=f)
    (q : ℝ) (hq : 0<q) (t : ℝ≥0) (herase : ‖U.operators t‖≤q) :
    (t0:ℝ)*Real.log q/Real.log (1-eta)≤(t:ℝ) :=
  clock_from_power t0 t h0 eta he0 he q hq
    ((closure_norm_all_time U L hL hp hg P t0 h0 eta he hc f hf hPf t).trans herase)

theorem zero_retention_norm (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hi : IsIdempotentElem P) (hP : IsSelfAdjoint P)
    (hr : ∃ g∈P.range,g≠0) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ))
    (hc : ‖P*U.operators t0*P-P‖≤0) (t : ℝ≥0) : ‖U.operators t‖=1 := by
  have hb := norm_all_time U L hL hp hg P hi hP hr t0 h0 0 (by norm_num) hc t
  simp only [sub_zero,Real.one_rpow] at hb
  exact le_antisymm (supplied_semigroup_contraction U L hL hp hg t) hb
end Complex

section Real
variable [InnerProductSpace ℝ H]
theorem real_closure_norm_all_time (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (f : H) (hf : ‖f‖=1) (hPf : P f=f)
    (t : ℝ≥0) : (1-eta)^((t:ℝ)/(t0:ℝ))≤‖U.operators t‖ := by
  have hfn : f≠0 := by intro hz; simp [hz] at hf
  letI : Nontrivial H := nontrivial_of_ne f 0 hfn
  have hh := re_inner_le_norm (𝕜:=ℝ) f (U.operators t0 f)
  rw [hf,one_mul] at hh
  have hb := (closure_correlation (U.operators t0) P eta hc f hf hPf).trans
    (hh.trans (by simpa only [hf,mul_one] using (U.operators t0).le_opNorm f))
  rw [real_norm_power U L hL hp hg t0 h0 t]
  exact Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)

theorem real_closure_erasure_time (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (f : H) (hf : ‖f‖=1) (hPf : P f=f)
    (q : ℝ) (hq : 0<q) (t : ℝ≥0) (herase : ‖U.operators t‖≤q) :
    (t0:ℝ)*Real.log q/Real.log (1-eta)≤(t:ℝ) :=
  clock_from_power t0 t h0 eta he0 he q hq
    ((real_closure_norm_all_time U L hL hp hg P t0 h0 eta he hc f hf hPf t).trans herase)

theorem real_zero_retention_norm (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (P : H →L[ℝ] H) (hi : IsIdempotentElem P) (hP : IsSelfAdjoint P)
    (hr : ∃ g∈P.range,g≠0) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ))
    (hc : ‖P*U.operators t0*P-P‖≤0) (t : ℝ≥0) : ‖U.operators t‖=1 := by
  have hb := real_norm_all_time U L hL hp hg P hi hP hr t0 h0 0 (by norm_num) hc t
  simp only [sub_zero,Real.one_rpow] at hb
  have ht := supplied_semigroup_contraction U.complexify (complexGraph L)
    (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp) (real_complex_generator_graph U L hg) t
  change ‖extendOperator (U.operators t)‖≤1 at ht
  rw [extendOperator_norm] at ht
  exact le_antisymm ht hb
end Real
end QuantitativeClosuresPaper3.Retention
