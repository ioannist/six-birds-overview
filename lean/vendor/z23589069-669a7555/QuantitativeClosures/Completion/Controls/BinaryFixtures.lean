import QuantitativeClosures.Completion.Controls.BinaryQuantities
noncomputable section
namespace QuantitativeClosures.Completion.Controls.BinaryDiagonal
open QuantitativeClosures.Completion
set_option maxHeartbeats 1000000
theorem metastable_original_quantities :
    ‖FourStateProbability.physicalP-FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)*FourStateProbability.physicalP‖=1/8 ∧
    ‖FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)*(1-FourStateProbability.physicalP)‖=0 ∧
    ‖(1-FourStateProbability.physicalP)*Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)*(1-FourStateProbability.physicalP)‖=1/8 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)-FourStateProbability.physicalP‖=1/8 ∧ ‖Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)‖=7/8 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)*Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)-Unbounded.BinaryProduct.physicalOperator (7/8) (1/8)‖=7/64 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual_retention _ _ (by norm_num)]
    try norm_num
  · exact actual_leakage_zero _ _
  · rw [actual_hidden_norm _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_closure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_erasure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_idempotence_norm]
    try norm_num
theorem conserved_original_quantities :
    ‖FourStateProbability.physicalP-FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (1) (1/4)*FourStateProbability.physicalP‖=0 ∧
    ‖FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (1) (1/4)*(1-FourStateProbability.physicalP)‖=0 ∧
    ‖(1-FourStateProbability.physicalP)*Unbounded.BinaryProduct.physicalOperator (1) (1/4)*(1-FourStateProbability.physicalP)‖=1/4 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (1) (1/4)-FourStateProbability.physicalP‖=1/4 ∧ ‖Unbounded.BinaryProduct.physicalOperator (1) (1/4)‖=1 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (1) (1/4)*Unbounded.BinaryProduct.physicalOperator (1) (1/4)-Unbounded.BinaryProduct.physicalOperator (1) (1/4)‖=3/16 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual_retention _ _ (by norm_num)]
    try norm_num
  · exact actual_leakage_zero _ _
  · rw [actual_hidden_norm _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_closure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_erasure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_idempotence_norm]
    try norm_num
theorem identity_coarse_original_quantities :
    ‖FourStateProbability.physicalP-FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (1) (1)*FourStateProbability.physicalP‖=0 ∧
    ‖FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (1) (1)*(1-FourStateProbability.physicalP)‖=0 ∧
    ‖(1-FourStateProbability.physicalP)*Unbounded.BinaryProduct.physicalOperator (1) (1)*(1-FourStateProbability.physicalP)‖=1 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (1) (1)-FourStateProbability.physicalP‖=1 ∧ ‖Unbounded.BinaryProduct.physicalOperator (1) (1)‖=1 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (1) (1)*Unbounded.BinaryProduct.physicalOperator (1) (1)-Unbounded.BinaryProduct.physicalOperator (1) (1)‖=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual_retention _ _ (by norm_num)]
    try norm_num
  · exact actual_leakage_zero _ _
  · rw [actual_hidden_norm _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_closure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_erasure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_idempotence_norm]
    try norm_num
theorem lumpable_escape_original_quantities :
    ‖FourStateProbability.physicalP-FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)*FourStateProbability.physicalP‖=1/2 ∧
    ‖FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)*(1-FourStateProbability.physicalP)‖=0 ∧
    ‖(1-FourStateProbability.physicalP)*Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)*(1-FourStateProbability.physicalP)‖=1/4 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)-FourStateProbability.physicalP‖=1/2 ∧ ‖Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)‖=1/2 ∧
    ‖Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)*Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)-Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)‖=1/4 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual_retention _ _ (by norm_num)]
    try norm_num
  · exact actual_leakage_zero _ _
  · rw [actual_hidden_norm _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_closure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_erasure _ _ (by norm_num) (by norm_num)]
    try norm_num
  · rw [actual_idempotence_norm]
    try norm_num
end QuantitativeClosures.Completion.Controls.BinaryDiagonal
