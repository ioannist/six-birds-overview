import QuantitativeClosures.Completion.Unbounded.BinarySharpParameters
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Exact actual physical erasure time, not a stage count or a sampled clock. -/
theorem sharp_original_erasure_attainment (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ)
    (he0 : 0<eta) (he : eta<1/2) (q : ℝ) (hq0 : 0<q) (hq1 : q<1-eta) :
    ∃ t : ℝ≥0, (t:ℝ)=(t0:ℝ)*Real.log q/Real.log (1-eta) ∧
      ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t‖=q ∧
      inner ℝ retainedUnit
        ((physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t retainedUnit)=q := by
  obtain ⟨ha,hab⟩ := sharp_rates t0 ht0 eta he0 he
  have hqneg : Real.log q<0 := Real.log_neg hq0 (by linarith)
  have hret : Real.log (1-eta)<0 := Real.log_neg (by linarith) (by linarith)
  have hretne := hret.ne
  have hane := ha.ne'
  have ht : 0≤-Real.log q/retainedRate t0 eta := div_nonneg (neg_nonneg.mpr hqneg.le) ha.le
  let t := Real.toNNReal (-Real.log q/retainedRate t0 eta)
  have htv : (t:ℝ)=-Real.log q/retainedRate t0 eta := Real.coe_toNNReal (-Real.log q/retainedRate t0 eta) ht
  have heq : -retainedRate t0 eta*(t:ℝ)=Real.log q := by
    rw [htv]
    field_simp
  refine ⟨t,?_,?_,?_⟩
  · rw [htv]
    unfold retainedRate
    field_simp
  · rw [physicalSemigroup_norm _ _ ha.le hab,heq,Real.exp_log hq0]
  · rw [retainedUnit_correlation,heq,Real.exp_log hq0]
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
