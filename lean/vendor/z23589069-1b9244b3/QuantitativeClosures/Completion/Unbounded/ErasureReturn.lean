import QuantitativeClosures.Completion.Unbounded.RetentionCorrelation
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The original nonconstant-range premise earns an actual normalized retained vector. -/
theorem retained_unit_of_nonzero_range (P : H →L[ℂ] H) (hi : IsIdempotentElem P)
    (hr : ∃ g∈P.range, g≠0) : ∃ f : H, ‖f‖=1 ∧ P f=f := by
  obtain ⟨g,⟨v,hv⟩,hg⟩ := hr
  change P v=g at hv
  have hPg : P g=g := by
    have hh := congrArg (fun T : H →L[ℂ] H => T v) hi
    change P (P v)=P v at hh
    rwa [hv] at hh
  have hgn : ‖g‖≠0 := norm_ne_zero_iff.mpr hg
  refine ⟨(‖g‖⁻¹:ℂ) • g,?_,?_⟩
  · simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg g)]
    exact inv_mul_cancel₀ hgn
  · rw [map_smul,hPg]

/-- Actual operator norm is bounded below by a genuine unit-vector correlation. -/
theorem unit_correlation_le_norm (T : H →L[ℂ] H) (f : H) (hf : ‖f‖=1) :
    (inner ℂ f (T f)).re≤‖T‖ := by
  have hh := re_inner_le_norm (𝕜:=ℂ) f (T f)
  have hn := T.le_opNorm f
  rw [hf,one_mul] at hh
  rw [hf,mul_one] at hn
  exact hh.trans hn

/-- Original early erasure obstruction for a NONZERO retained range, not an input unit witness. -/
theorem closure_early_erasure_impossible (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hi : IsIdempotentElem P) (hr : ∃ g∈P.range, g≠0)
    (t0 : ℝ≥0) (eta : ℝ) (hc : ‖U.operators t0-P‖≤eta)
    (q : ℝ) (hq : q<1-eta) (t : ℝ≥0) (ht : t≤t0) : ¬ ‖U.operators t‖≤q := by
  obtain ⟨f,hf,hPf⟩ := retained_unit_of_nonzero_range P hi hr
  have hb := (closure_retention_early U L hL hp hg P t0 eta hc f hf hPf t ht).trans
    (unit_correlation_le_norm (U.operators t) f hf)
  exact not_le_of_gt (lt_of_lt_of_le hq hb)

/-- Negative-log clock with the correct inequality direction, for the original operator norm. -/
theorem closure_erasure_time (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (hi : IsIdempotentElem P) (hr : ∃ g∈P.range, g≠0)
    (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (q : ℝ) (hq0 : 0<q) (hq1 : q<1-eta)
    (t : ℝ≥0) (hcq : ‖U.operators t‖≤q) :
    (t0:ℝ)*Real.log q/Real.log (1-eta)≤(t:ℝ) := by
  have ht : t0≤t := by
    by_contra h
    exact closure_early_erasure_impossible U L hL hp hg P hi hr t0 eta hc q hq1 t
      (le_of_lt (lt_of_not_ge h)) hcq
  obtain ⟨f,hf,hPf⟩ := retained_unit_of_nonzero_range P hi hr
  have hb := (closure_retention_all_time U L hL hp hg P t0 h0 eta he1 hc f hf hPf t ht).trans
    ((unit_correlation_le_norm (U.operators t) f hf).trans hcq)
  have hc0 : 0<1-eta := by linarith
  have hl : Real.log (1-eta)<0 := Real.log_neg hc0 (by linarith)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hc0 _) hb
  rw [Real.log_rpow hc0] at hlog
  apply (div_le_iff_of_neg hl).mpr
  have hm := mul_le_mul_of_nonneg_right hlog h0.le
  have he : ((t:ℝ)/(t0:ℝ)*Real.log (1-eta))*(t0:ℝ)=(t:ℝ)*Real.log (1-eta) := by
    field_simp
  rw [he] at hm
  nlinarith
end QuantitativeClosures.Completion.Unbounded
