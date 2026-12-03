import QuantitativeClosures.Completion.Unbounded.BinarySharpClosure
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.Completion
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

def retainedRate (t0 : ℝ≥0) (eta : ℝ) : ℝ := -Real.log (1-eta)/(t0:ℝ)
def hiddenRate (t0 : ℝ≥0) (eta : ℝ) : ℝ := -Real.log eta/(t0:ℝ)

theorem sharp_rates (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ) (he0 : 0<eta) (he : eta<1/2) :
    0<retainedRate t0 eta ∧ retainedRate t0 eta≤hiddenRate t0 eta := by
  have hret : 0<1-eta := by linarith
  have hl := Real.log_neg hret (show 1-eta<1 by linarith)
  have hlog := Real.log_le_log he0 (show eta≤1-eta by linarith)
  constructor
  · exact div_pos (neg_pos.mpr hl) ht0
  · exact (div_le_div_iff_of_pos_right ht0).mpr (neg_le_neg hlog)

theorem sharp_decay_at_scale (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ)
    (he0 : 0<eta) (he : eta<1/2) :
    decay (retainedRate t0 eta) t0=1-eta ∧ decay (hiddenRate t0 eta) t0=eta := by
  have hn := ht0.ne'
  have hr : -(-Real.log (1-eta)/(t0:ℝ))*(t0:ℝ)=Real.log (1-eta) := by field_simp
  have hs : -(-Real.log eta/(t0:ℝ))*(t0:ℝ)=Real.log eta := by field_simp
  constructor
  · unfold decay retainedRate
    rw [hr,Real.exp_log (show 0<1-eta by linarith)]
  · unfold decay hiddenRate
    rw [hs,Real.exp_log he0]

theorem sharp_correlation_all_time (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ)
    (he0 : 0<eta) (he : eta<1/2) (t : ℝ≥0) :
    inner ℝ retainedUnit ((physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t retainedUnit)=
      (1-eta)^((t:ℝ)/(t0:ℝ)) := by
  rw [retainedUnit_correlation,Real.rpow_def_of_pos (show 0<1-eta by linarith)]
  congr 1
  unfold retainedRate
  field_simp

/-- Arbitrary physical t0 and eta: actual fixed-lens centered probability model and exact closure norm. -/
theorem sharp_original_probability_closure (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ)
    (he0 : 0<eta) (he : eta<1/2) :
    ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0-
      FourStateProbability.physicalP‖=eta ∧
    (∀ t : ℝ≥0, ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t‖=
      Real.exp (-retainedRate t0 eta*(t:ℝ))) ∧
    (∀ t : ℝ≥0, inner ℝ retainedUnit
      ((physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t retainedUnit)=
        (1-eta)^((t:ℝ)/(t0:ℝ))) := by
  obtain ⟨hr,hs⟩ := sharp_decay_at_scale t0 ht0 eta he0 he
  obtain ⟨ha,hab⟩ := sharp_rates t0 ht0 eta he0 he
  refine ⟨?_,fun t => physicalSemigroup_norm _ _ ha.le hab t,
    sharp_correlation_all_time t0 ht0 eta he0 he⟩
  rw [physicalSemigroup_operator,hr,hs]
  exact physicalOperator_closure_exact eta he0.le (by linarith)
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
