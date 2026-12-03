import QuantitativeClosures.Completion.Unbounded.BinaryProductPositive
import QuantitativeClosures.Completion.Unbounded.BinarySharpParameters
import QuantitativeClosures.Completion.Unbounded.RealSharpIdempotence
import QuantitativeClosures.Completion.Unbounded.UnitEigenvectorNorm
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.Completion
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem physicalOperator_idempotence_exact (eta : ℝ) (he0 : 0≤eta) (he : eta<1/2) :
    ‖physicalOperator (1-eta) eta*physicalOperator (1-eta) eta-physicalOperator (1-eta) eta‖=
      eta*(1-eta) := by
  have her : 0≤1-eta := by linarith
  have he1 : eta≤1 := by linarith
  have hsr : eta≤1-eta := by linarith
  let T := physicalOperator (1-eta) eta
  have hn : ‖T‖≤1 := by
    rw [physicalOperator_norm _ _ her he0 hsr he1]
    linarith
  have hupper := real_near_projection_sharp_idempotence T FourStateProbability.physicalP
    (physicalOperator_isPositive _ _ her he0) hn FourStateProbability.physical_projection_selfAdjoint
    FourStateProbability.physical_projection_idempotent eta he0 he
    (by rw [physicalOperator_closure_exact eta he0 he1])
  apply le_antisymm hupper
  have hh := unit_eigenvector_idempotence_lower T retainedUnit retainedUnit_norm (1-eta)
    (retainedUnit_eigenvector (1-eta) eta)
  have hsc : (1-eta)*(1-eta)-(1-eta)=-(eta*(1-eta)) := by ring
  have hq : 0≤eta*(1-eta) := mul_nonneg he0 her
  rw [hsc,abs_neg,abs_of_nonneg hq] at hh
  exact hh

/-- Simultaneously exact idempotence at every original positive physical time scale. -/
theorem sharp_original_probability_idempotence (t0 : ℝ≥0) (ht0 : 0<(t0:ℝ)) (eta : ℝ)
    (he0 : 0<eta) (he : eta<1/2) :
    ‖(physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0*
      (physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0-
      (physicalSemigroup (retainedRate t0 eta) (hiddenRate t0 eta)).operators t0‖=eta*(1-eta) := by
  obtain ⟨hr,hs⟩ := sharp_decay_at_scale t0 ht0 eta he0 he
  rw [physicalSemigroup_operator,hr,hs]
  exact physicalOperator_idempotence_exact eta he0.le he
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
