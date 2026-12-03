import QuantitativeClosures.Completion.Controls.BinaryFixtures
import QuantitativeClosures.Completion.Unbounded.BinaryProductPositive
noncomputable section
namespace QuantitativeClosures.Completion.Controls.BinaryDiagonal
open QuantitativeClosures.Completion QuantitativeClosures.FourState
set_option maxHeartbeats 1000000
def scalarProduct (r : ℕ→ℝ) : ℕ→ℝ | 0=>1 | n+1=>r n*scalarProduct r n
theorem original_full_formula (r s : ℕ→ℝ) (n : ℕ) :
    full FourStateProbability.physicalP (fun j=>Unbounded.BinaryProduct.physicalOperator (r j) (s j)) n=
      physical (scalarProduct r n) 0 0 := by
  induction n with
  | zero=>exact actual_lens
  | succ n ih=>
    rw [full,ih,original_operator,physical_mul]
    simp only [mul_zero,scalarProduct]
theorem original_retained_formula (r s : ℕ→ℝ) (n : ℕ) :
    retained FourStateProbability.physicalP (fun j=>Unbounded.BinaryProduct.physicalOperator (r j) (s j)) n=
      physical (scalarProduct r n) 0 0 := by
  induction n with
  | zero=>exact actual_lens
  | succ n ih=>
    rw [retained,ih,actual_lens,original_operator,physical_mul,physical_mul,physical_mul]
    simp only [one_mul,mul_one,zero_mul,mul_zero,scalarProduct]
theorem every_prefix_projected_error_zero (r s : ℕ→ℝ) (n : ℕ) :
    ‖compressed FourStateProbability.physicalP (fun j=>Unbounded.BinaryProduct.physicalOperator (r j) (s j)) n-
      retained FourStateProbability.physicalP (fun j=>Unbounded.BinaryProduct.physicalOperator (r j) (s j)) n‖=0 := by
  unfold compressed
  rw [original_full_formula,original_retained_formula,actual_lens,physical_mul]
  simp only [one_mul,zero_mul,sub_self,norm_zero]
theorem actual_macro_escape (r s : ℝ) (i : Fin 4) :
    (∑ j : Fin 4,if x j≠x i then Unbounded.BinaryProduct.kernel r s i j else 0)=(1-r)/2 := by
  fin_cases i <;> simp [Unbounded.BinaryProduct.kernel,x,y,Fin.sum_univ_succ] <;> norm_num <;> ring
theorem actual_escape_with_zero_prediction :
    (∀ i : Fin 4,(∑ j : Fin 4,if x j≠x i then Unbounded.BinaryProduct.kernel (1/2) (1/4) i j else 0)=1/4) ∧
    (∀ n : ℕ,‖compressed FourStateProbability.physicalP
      (fun _=>Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)) n-
      retained FourStateProbability.physicalP
        (fun _=>Unbounded.BinaryProduct.physicalOperator (1/2) (1/4)) n‖=0) := by
  refine ⟨?_,fun n=>every_prefix_projected_error_zero _ _ n⟩
  intro i
  rw [actual_macro_escape]
  norm_num
theorem original_retained_power (r s : ℝ) (n : ℕ) :
    ((Unbounded.BinaryProduct.physicalOperator r s)^n) Unbounded.BinaryProduct.retainedUnit=
      r^n • Unbounded.BinaryProduct.retainedUnit := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ']
    change Unbounded.BinaryProduct.physicalOperator r s
      (((Unbounded.BinaryProduct.physicalOperator r s)^n) Unbounded.BinaryProduct.retainedUnit)=_
    rw [ih,map_smul,Unbounded.BinaryProduct.retainedUnit_eigenvector,smul_smul,pow_succ]
theorem original_retained_discrete_correlation (r s : ℝ) (n : ℕ) :
    inner ℝ Unbounded.BinaryProduct.retainedUnit
      (((Unbounded.BinaryProduct.physicalOperator r s)^n) Unbounded.BinaryProduct.retainedUnit)=r^n := by
  rw [original_retained_power,inner_smul_right]
  have h : inner ℝ Unbounded.BinaryProduct.retainedUnit Unbounded.BinaryProduct.retainedUnit=1 := by
    have hn : ‖Unbounded.BinaryProduct.retainedUnit‖=1 :=
      Unbounded.BinaryProduct.retainedUnit_norm
    have hh := (norm_sq_eq_re_inner (𝕜:=ℝ) Unbounded.BinaryProduct.retainedUnit).symm
    change inner ℝ Unbounded.BinaryProduct.retainedUnit Unbounded.BinaryProduct.retainedUnit =
      ‖Unbounded.BinaryProduct.retainedUnit‖^2 at hh
    simpa only [hn,one_pow] using hh
  rw [h]
  ring
end QuantitativeClosures.Completion.Controls.BinaryDiagonal
