import QuantitativeClosures.Completion.Controls.BinaryQuantities
import QuantitativeClosures.Completion.Unbounded.BinaryProductPositive
noncomputable section
namespace QuantitativeClosures.Completion.Controls.BinaryDiagonal
open QuantitativeClosures.Completion QuantitativeClosures.Completion.Unbounded.BinaryProduct
open scoped NNReal
set_option maxHeartbeats 1000000
theorem original_all_rate_certificates (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (t : ℝ≥0) :
    ‖(physicalSemigroup a b).operators t‖=max (decay a t) (decay b t) ∧
    ‖(physicalSemigroup a b).operators t-FourStateProbability.physicalP‖=max (1-decay a t) (decay b t) ∧
    ‖FourStateProbability.physicalP-FourStateProbability.physicalP*(physicalSemigroup a b).operators t*FourStateProbability.physicalP‖=1-decay a t ∧
    ‖(1-FourStateProbability.physicalP)*(physicalSemigroup a b).operators t*(1-FourStateProbability.physicalP)‖=decay b t ∧
    ‖FourStateProbability.physicalP*(physicalSemigroup a b).operators t*(1-FourStateProbability.physicalP)‖=0 ∧
    ‖((physicalSemigroup a b).operators t)^2-(physicalSemigroup a b).operators t‖=
      max |(decay a t)^2-decay a t| (max |(decay b t)^2-decay b t|
        |(decay a t)^2*(decay b t)^2-decay a t*decay b t|) := by
  rw [physicalSemigroup_operator]
  refine ⟨actual_erasure _ _ (decay_unit_interval a ha t) (decay_unit_interval b hb t),
    actual_closure _ _ (decay_unit_interval a ha t) (decay_unit_interval b hb t),
    actual_retention _ _ (decay_unit_interval a ha t).2,
    actual_hidden_norm _ _ (decay_unit_interval a ha t) (decay_unit_interval b hb t).1,
    actual_leakage_zero _ _,?_⟩
  have h : (decay a t*decay b t)*(decay a t*decay b t)=
      (decay a t*decay a t)*(decay b t*decay b t) := by ring
  simpa only [pow_two,h] using actual_idempotence_norm (decay a t) (decay b t)
end QuantitativeClosures.Completion.Controls.BinaryDiagonal
