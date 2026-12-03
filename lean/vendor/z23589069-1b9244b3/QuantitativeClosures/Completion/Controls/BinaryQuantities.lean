import QuantitativeClosures.Completion.Controls.BinaryDiagonalAlgebra
noncomputable section
namespace QuantitativeClosures.Completion.Controls.BinaryDiagonal
open QuantitativeClosures.Completion
set_option maxHeartbeats 1000000
theorem actual_max_norm (a b d : ℝ) : ‖physical a b d‖=max |a| (max |b| |d|) := by
  apply physical_norm
  · exact (abs_nonneg a).trans (le_max_left _ _)
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · rcases le_total |a| (max |b| |d|) with h|h
    · rw [max_eq_right h]
      rcases le_total |b| |d| with hb|hb
      · exact Or.inr (Or.inr (max_eq_right hb).symm)
      · exact Or.inr (Or.inl (max_eq_left hb).symm)
    · exact Or.inl (max_eq_left h).symm
theorem actual_erasure (r s : ℝ) (hr : r∈Set.Icc 0 1) (hs : s∈Set.Icc 0 1) :
    ‖Unbounded.BinaryProduct.physicalOperator r s‖=max r s := by
  rw [original_operator]
  apply physical_norm
  · exact hr.1.trans (le_max_left _ _)
  · rw [abs_of_nonneg hr.1];exact le_max_left _ _
  · rw [abs_of_nonneg hs.1];exact le_max_right _ _
  · rw [abs_of_nonneg (mul_nonneg hr.1 hs.1)]
    exact (mul_le_of_le_one_right hr.1 hs.2).trans (le_max_left _ _)
  · rcases le_total r s with h|h
    · exact Or.inr (Or.inl (by rw [abs_of_nonneg hs.1,max_eq_right h]))
    · exact Or.inl (by rw [abs_of_nonneg hr.1,max_eq_left h])
theorem closure_formula (r s : ℝ) : Unbounded.BinaryProduct.physicalOperator r s-
    FourStateProbability.physicalP=physical (r-1) s (r*s) := by
  rw [original_operator,actual_lens,physical_sub]
  norm_num
theorem retention_formula (r s : ℝ) : FourStateProbability.physicalP-
    FourStateProbability.physicalP*Unbounded.BinaryProduct.physicalOperator r s*FourStateProbability.physicalP=
      physical (1-r) 0 0 := by
  rw [actual_lens,original_operator,physical_mul,physical_mul,physical_sub]
  norm_num
theorem hidden_formula (r s : ℝ) : (1-FourStateProbability.physicalP)*
    Unbounded.BinaryProduct.physicalOperator r s*(1-FourStateProbability.physicalP)=physical 0 s (r*s) := by
  rw [actual_hidden,original_operator,physical_mul,physical_mul]
  norm_num
theorem leakage_formula (r s : ℝ) : FourStateProbability.physicalP*
    Unbounded.BinaryProduct.physicalOperator r s*(1-FourStateProbability.physicalP)=physical 0 0 0 := by
  rw [actual_hidden,actual_lens,original_operator,physical_mul,physical_mul]
  norm_num
theorem idempotence_formula (r s : ℝ) : Unbounded.BinaryProduct.physicalOperator r s*
    Unbounded.BinaryProduct.physicalOperator r s-Unbounded.BinaryProduct.physicalOperator r s=
      physical (r*r-r) (s*s-s) ((r*s)*(r*s)-r*s) := by
  rw [original_operator,physical_mul,physical_sub]
theorem actual_closure (r s : ℝ) (hr : r∈Set.Icc 0 1) (hs : s∈Set.Icc 0 1) :
    ‖Unbounded.BinaryProduct.physicalOperator r s-FourStateProbability.physicalP‖=max (1-r) s := by
  rw [closure_formula]
  apply physical_norm
  · exact (sub_nonneg.mpr hr.2).trans (le_max_left _ _)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr.2)];exact le_max_left _ _
  · rw [abs_of_nonneg hs.1];exact le_max_right _ _
  · rw [abs_of_nonneg (mul_nonneg hr.1 hs.1)]
    exact (mul_le_of_le_one_left hs.1 hr.2).trans (le_max_right _ _)
  · rcases le_total (1-r) s with h|h
    · exact Or.inr (Or.inl (by rw [abs_of_nonneg hs.1,max_eq_right h]))
    · exact Or.inl (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr.2),max_eq_left h])
theorem actual_retention (r s : ℝ) (hr : r≤1) :
    ‖FourStateProbability.physicalP-FourStateProbability.physicalP*
      Unbounded.BinaryProduct.physicalOperator r s*FourStateProbability.physicalP‖=1-r := by
  rw [retention_formula]
  apply physical_norm <;> simp [abs_of_nonneg (sub_nonneg.mpr hr),sub_nonneg.mpr hr]
theorem actual_hidden_norm (r s : ℝ) (hr : r∈Set.Icc 0 1) (hs : 0≤s) :
    ‖(1-FourStateProbability.physicalP)*Unbounded.BinaryProduct.physicalOperator r s*
      (1-FourStateProbability.physicalP)‖=s := by
  rw [hidden_formula]
  apply physical_norm
  · exact hs
  · simpa using hs
  · simp [abs_of_nonneg hs]
  · rw [abs_of_nonneg (mul_nonneg hr.1 hs)]
    exact mul_le_of_le_one_left hs hr.2
  · exact Or.inr (Or.inl (abs_of_nonneg hs))
theorem actual_leakage_zero (r s : ℝ) : ‖FourStateProbability.physicalP*
    Unbounded.BinaryProduct.physicalOperator r s*(1-FourStateProbability.physicalP)‖=0 := by
  rw [leakage_formula,actual_max_norm]
  norm_num
theorem actual_idempotence_norm (r s : ℝ) : ‖Unbounded.BinaryProduct.physicalOperator r s*
    Unbounded.BinaryProduct.physicalOperator r s-Unbounded.BinaryProduct.physicalOperator r s‖=
      max |r*r-r| (max |s*s-s| |(r*s)*(r*s)-r*s|) := by
  rw [idempotence_formula,actual_max_norm]
end QuantitativeClosures.Completion.Controls.BinaryDiagonal
