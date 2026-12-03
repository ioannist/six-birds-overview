import QuantitativeClosures.Completion.Unbounded.RealRetentionReturn
import QuantitativeClosures.Completion.Unbounded.RealGraphSpectrumReturn
noncomputable section
namespace QuantitativeClosuresPaper2.Retention
open QuantitativeClosures.Completion.Unbounded
open scoped NNReal
set_option maxHeartbeats 1000000
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The retained compression alone supplies the correlation at the reference time. -/
theorem retained_correlation (S P : H →L[𝕜] H) (hP : IsSelfAdjoint P)
    (a : ℝ) (h : ‖P*S*P-P‖ ≤ a) (f : H) (hf : ‖f‖=1) (hPf : P f=f) :
    1-a ≤ RCLike.re (inner 𝕜 f (S f)) := by
  have hn := (P*S*P-P).le_opNorm f
  have hh := re_inner_le_norm (𝕜:=𝕜) f ((P-P*S*P) f)
  have he : (P-P*S*P) f = -((P*S*P-P) f) := by simp only [ContinuousLinearMap.sub_apply]; abel
  have hnorm : ‖(P-P*S*P) f‖ = ‖(P*S*P-P) f‖ := by rw [he,norm_neg]
  rw [hnorm,hf,one_mul] at hh
  rw [hf,mul_one] at hn
  have hs : inner 𝕜 f ((P*S*P) f) = inner 𝕜 f (S f) := by
    simp only [ContinuousLinearMap.mul_apply,hPf]
    have hhP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP) f (S f)
    change inner 𝕜 (P f) (S f) = inner 𝕜 f (P (S f)) at hhP
    rw [hPf] at hhP
    exact hhP.symm
  have hself : RCLike.re (inner 𝕜 f f) = 1 := by rw [← norm_sq_eq_re_inner,hf]; norm_num
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,map_sub,hPf,hs,hself] at hh
  simp only [ContinuousLinearMap.sub_apply,hPf] at hn
  linarith

section Complex
variable [InnerProductSpace ℂ H]

theorem correlation_late (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hP : IsSelfAdjoint P) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ))
    (a : ℝ) (ha : a<1) (hc : ‖P*U.operators t0*P-P‖≤a)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) (t : ℝ≥0) (ht : t0≤t) :
    (1-a)^((t:ℝ)/(t0:ℝ)) ≤ (inner ℂ f (U.operators t f)).re := by
  have hb := retained_correlation (U.operators t0) P hP a hc f hf hPf
  exact (Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)).trans
    (supplied_correlation_power U L hL hp hg f hf t0 t h0 ht)

theorem correlation_early (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hP : IsSelfAdjoint P) (t0 : ℝ≥0) (a : ℝ)
    (hc : ‖P*U.operators t0*P-P‖≤a)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) (t : ℝ≥0) (ht : t≤t0) :
    1-a ≤ (inner ℂ f (U.operators t f)).re :=
  (retained_correlation (U.operators t0) P hP a hc f hf hPf).trans
    (supplied_correlation_antitone U L hL hp hg f t t0 ht)

theorem norm_power [Nontrivial H] (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (t : ℝ≥0) :
    ‖U.operators t‖ = ‖U.operators t0‖^((t:ℝ)/(t0:ℝ)) := by
  rw [supplied_norm_spectral_gap U L hL hp hg t,
    supplied_norm_spectral_gap U L hL hp hg t0,← Real.exp_mul]
  congr 1
  field_simp

theorem norm_all_time (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hi : IsIdempotentElem P) (hP : IsSelfAdjoint P)
    (hr : ∃ g∈P.range, g≠0) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (a : ℝ) (ha : a<1)
    (hc : ‖P*U.operators t0*P-P‖≤a) (t : ℝ≥0) :
    (1-a)^((t:ℝ)/(t0:ℝ)) ≤ ‖U.operators t‖ := by
  obtain ⟨f,hf,hPf⟩ := retained_unit_of_nonzero_range P hi hr
  have hfn : f≠0 := by intro hz; simp [hz] at hf
  letI : Nontrivial H := nontrivial_of_ne f 0 hfn
  have hb := (retained_correlation (U.operators t0) P hP a hc f hf hPf).trans
    (unit_correlation_le_norm (U.operators t0) f hf)
  rw [norm_power U L hL hp hg t0 h0 t]
  exact Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)
end Complex

/-- The clock applies to all q in (0,1), including early times. -/
theorem clock_from_power (t0 t : ℝ≥0) (h0 : 0<(t0:ℝ))
    (a : ℝ) (ha0 : 0<a) (ha1 : a<1) (q : ℝ) (hq : 0<q)
    (hb : (1-a)^((t:ℝ)/(t0:ℝ)) ≤ q) :
    (t0:ℝ)*Real.log q/Real.log (1-a) ≤ (t:ℝ) := by
  have hc0 : 0<1-a := by linarith
  have hl : Real.log (1-a)<0 := Real.log_neg hc0 (by linarith)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hc0 _) hb
  rw [Real.log_rpow hc0] at hlog
  apply (div_le_iff_of_neg hl).mpr
  have hm := mul_le_mul_of_nonneg_right hlog h0.le
  have he : ((t:ℝ)/(t0:ℝ)*Real.log (1-a))*(t0:ℝ)=(t:ℝ)*Real.log (1-a) := by field_simp
  rw [he] at hm
  nlinarith

section ComplexClock
variable [InnerProductSpace ℂ H]
theorem erasure_time (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hi : IsIdempotentElem P) (hP : IsSelfAdjoint P)
    (hr : ∃ g∈P.range, g≠0) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ))
    (a : ℝ) (ha0 : 0<a) (ha1 : a<1) (hc : ‖P*U.operators t0*P-P‖≤a)
    (q : ℝ) (hq : 0<q) (t : ℝ≥0) (he : ‖U.operators t‖≤q) :
    (t0:ℝ)*Real.log q/Real.log (1-a) ≤ (t:ℝ) :=
  clock_from_power t0 t h0 a ha0 ha1 q hq
    ((norm_all_time U L hL hp hg P hi hP hr t0 h0 a ha1 hc t).trans he)
end ComplexClock
end QuantitativeClosuresPaper2.Retention
