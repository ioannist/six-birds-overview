import QuantitativeClosures.Completion.Unbounded.BinarySharpErasure
import QuantitativeClosures.Completion.Controls.BinaryFamilyCertificates
noncomputable section
namespace QuantitativeClosuresPaper2.Sharpness
open QuantitativeClosures.Completion QuantitativeClosures.Completion.Unbounded.BinaryProduct
open scoped NNReal

def fasterRate (t0 : ℝ≥0) (eta : ℝ) : ℝ := max (retainedRate t0 eta) (hiddenRate t0 eta)

theorem rates (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1) :
    0<retainedRate t0 eta ∧ retainedRate t0 eta≤fasterRate t0 eta := by
  refine ⟨div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) ht0,le_max_left _ _⟩

theorem decay_scale (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1) :
    decay (retainedRate t0 eta) t0=1-eta ∧ decay (fasterRate t0 eta) t0=min (1-eta) eta := by
  have hr : decay (retainedRate t0 eta) t0=1-eta := by
    unfold decay retainedRate
    have he : -(-Real.log (1-eta)/(t0:ℝ))*(t0:ℝ)=Real.log (1-eta) := by field_simp
    rw [he,Real.exp_log (by linarith : 0<1-eta)]
  have hs : decay (hiddenRate t0 eta) t0=eta := by
    unfold decay hiddenRate
    have he : -(-Real.log eta/(t0:ℝ))*(t0:ℝ)=Real.log eta := by field_simp
    rw [he,Real.exp_log he0]
  refine ⟨hr,?_⟩
  by_cases hab : retainedRate t0 eta ≤ hiddenRate t0 eta
  · have hd : decay (hiddenRate t0 eta) t0 ≤ decay (retainedRate t0 eta) t0 := by
      unfold decay
      apply Real.exp_le_exp.mpr
      nlinarith [t0.property]
    rw [hs,hr] at hd
    rw [fasterRate,max_eq_right hab,hs,min_eq_right hd]
  · have hd : decay (retainedRate t0 eta) t0 ≤ decay (hiddenRate t0 eta) t0 := by
      unfold decay
      apply Real.exp_le_exp.mpr
      have hh := le_of_not_ge hab
      nlinarith [t0.property]
    rw [hr,hs] at hd
    rw [fasterRate,max_eq_left (le_of_not_ge hab),hr,min_eq_left hd]

theorem equal_rates_large (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta)
    (he1 : eta<1) (he : 1/2≤eta) : fasterRate t0 eta=retainedRate t0 eta := by
  apply max_eq_left
  apply (div_le_div_iff_of_pos_right ht0).mpr
  apply neg_le_neg
  exact Real.log_le_log (by linarith) (by linarith)

/-- The old sharp rates are preserved on the original eta<1/2 range. -/
theorem original_rates_small (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta)
    (he : eta<1/2) : fasterRate t0 eta=hiddenRate t0 eta :=
  max_eq_right (sharp_rates t0 ht0 eta he0 he).2

theorem sharp_all_eta (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1) :
    ‖(physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t0-FourStateProbability.physicalP‖=eta ∧
    ‖FourStateProbability.physicalP*(physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t0*
      FourStateProbability.physicalP-FourStateProbability.physicalP‖=eta ∧
    (∀ t : ℝ≥0, ‖(physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t‖=
      (1-eta)^((t:ℝ)/(t0:ℝ)) ∧
      inner ℝ retainedUnit ((physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t retainedUnit)=
      (1-eta)^((t:ℝ)/(t0:ℝ))) := by
  obtain ⟨ha,hab⟩ := rates t0 ht0 eta he0 he1
  obtain ⟨hr,hs⟩ := decay_scale t0 ht0 eta he0 he1
  have hh := Controls.BinaryDiagonal.original_all_rate_certificates _ _ ha.le (ha.le.trans hab) t0
  refine ⟨?_,?_,?_⟩
  · rw [hh.2.1,hr,hs]
    simp only [sub_sub_cancel]
    exact max_eq_left (min_le_right _ _)
  · rw [norm_sub_rev,hh.2.2.1,hr]; ring
  · intro t
    have hc : Real.exp (-retainedRate t0 eta*(t:ℝ))=(1-eta)^((t:ℝ)/(t0:ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1; unfold retainedRate; field_simp
    exact ⟨(physicalSemigroup_norm _ _ ha.le hab t).trans hc,(retainedUnit_correlation _ _ t).trans hc⟩

theorem erasure_equality (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1)
    (q : ℝ) (hq0 : 0<q) (hq1 : q<1) :
    ∃ t : ℝ≥0, (t:ℝ)=(t0:ℝ)*Real.log q/Real.log (1-eta) ∧
      ‖(physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t‖=q ∧
      inner ℝ retainedUnit ((physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t retainedUnit)=q := by
  obtain ⟨ha,hab⟩ := rates t0 ht0 eta he0 he1
  have hqneg := Real.log_neg hq0 hq1
  have hl : Real.log (1-eta)<0 := Real.log_neg (by linarith) (by linarith)
  have ht : 0≤-Real.log q/retainedRate t0 eta := div_nonneg (neg_nonneg.mpr hqneg.le) ha.le
  let t := Real.toNNReal (-Real.log q/retainedRate t0 eta)
  have htv : (t:ℝ)=-Real.log q/retainedRate t0 eta := Real.coe_toNNReal _ ht
  have he : -retainedRate t0 eta*(t:ℝ)=Real.log q := by rw [htv]; field_simp
  refine ⟨t,?_,?_,?_⟩
  · rw [htv]; unfold retainedRate; field_simp
  · rw [physicalSemigroup_norm _ _ ha.le hab,he,Real.exp_log hq0]
  · rw [retainedUnit_correlation,he,Real.exp_log hq0]
/-- The exact threshold, including that erasure cannot occur earlier. -/
theorem erasure_threshold_iff (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he1 : eta<1)
    (q : ℝ) (hq0 : 0<q) (t : ℝ≥0) :
    ‖(physicalSemigroup (retainedRate t0 eta) (fasterRate t0 eta)).operators t‖≤q ↔
      (t0:ℝ)*Real.log q/Real.log (1-eta)≤(t:ℝ) := by
  obtain ⟨ha,hab⟩ := rates t0 ht0 eta he0 he1
  rw [physicalSemigroup_norm _ _ ha.le hab,← Real.le_log_iff_exp_le hq0]
  have hl : Real.log (1-eta)<0 := Real.log_neg (by linarith) (by linarith)
  rw [div_le_iff_of_neg hl]
  unfold retainedRate
  constructor
  · intro hh
    have hmul := mul_le_mul_of_nonneg_right hh ht0.le
    have he : (-(-Real.log (1-eta)/(t0:ℝ))*(t:ℝ))*(t0:ℝ)=(t:ℝ)*Real.log (1-eta) := by field_simp
    rw [he] at hmul
    nlinarith
  · intro hh
    have he : -(-Real.log (1-eta)/(t0:ℝ))*(t:ℝ)=(t:ℝ)*Real.log (1-eta)/(t0:ℝ) := by ring
    rw [he]
    exact (div_le_iff₀ ht0).mpr (by nlinarith)
end QuantitativeClosuresPaper2.Sharpness
