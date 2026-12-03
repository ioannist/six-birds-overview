import LadderCompose.SignedRow
import LadderCompose.Stochastic

open scoped BigOperators

namespace LadderCompose

/-- Exact finite L1 seminorm. -/
def l1 [Fintype α] (r : Row α) : Rat :=
  ∑ a, |r a|

/-- Total variation of a finite signed row. -/
def tv [Fintype α] (r : Row α) : Rat := l1 r / 2

@[simp] theorem tv_zero [Fintype α] : tv (zeroRow α) = 0 := by
  simp [tv, l1, zeroRow]

/-- L1 is nonnegative. -/
theorem l1_nonnegative [Fintype α] (r : Row α) : 0 ≤ l1 r := by
  classical
  exact Finset.sum_nonneg (fun a _ => abs_nonneg (r a))

/-- Total variation is nonnegative. -/
theorem tv_nonnegative [Fintype α] (r : Row α) : 0 ≤ tv r := by
  unfold tv
  exact div_nonneg (l1_nonnegative r) (by decide : (0 : Rat) ≤ 2)

/-- Exact stochastic right-contraction in L1. -/
theorem l1_rowMul_le [Fintype α] [Fintype β]
    (r : Row α) (K : StochasticKernel α β) :
    l1 (rowMul r K.val) ≤ l1 r := by
  classical
  calc
    l1 (rowMul r K.val)
        = ∑ b, |∑ a, r a * K.val a b| := rfl
    _ ≤ ∑ b, ∑ a, |r a * K.val a b| := by
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |r a| * (∑ b, K.val a b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [abs_mul, abs_of_nonneg (K.nonnegative a b)]
    _ = ∑ a, |r a| := by
      have h : ∀ a, (∑ b, K.val a b) = 1 := fun a => K.row_mass_one a
      simp [h]
    _ = l1 r := rfl

/-- Exact stochastic right-contraction in total variation. -/
theorem tv_stochastic_right_contraction [Fintype α] [Fintype β]
    (r : Row α) (K : StochasticKernel α β) :
    tv (rowMul r K.val) ≤ tv r := by
  unfold tv
  exact div_le_div_of_nonneg_right (l1_rowMul_le r K) (by decide : (0 : Rat) ≤ 2)

/-- L1 triangle inequality for pointwise row addition. -/
theorem l1_add_le [Fintype α] (r s : Row α) :
    l1 (addRow r s) ≤ l1 r + l1 s := by
  classical
  unfold l1 addRow
  calc
    (∑ a, |r a + s a|) ≤ ∑ a, (|r a| + |s a|) := by
      apply Finset.sum_le_sum
      intro a ha
      exact abs_add_le (r a) (s a)
    _ = (∑ a, |r a|) + ∑ a, |s a| := Finset.sum_add_distrib

/-- TV triangle inequality for pointwise row addition. -/
theorem tv_add_le [Fintype α] (r s : Row α) :
    tv (addRow r s) ≤ tv r + tv s := by
  unfold tv
  have h := l1_add_le r s
  have hdiv := div_le_div_of_nonneg_right h (by decide : (0 : Rat) ≤ 2)
  simpa [add_div] using hdiv

/-- Exact TV scaling by a nonnegative rational. -/
theorem tv_scale_of_nonneg [Fintype α]
    (c : Rat) (hc : 0 ≤ c) (r : Row α) :
    tv (scaleRow c r) = c * tv r := by
  classical
  unfold tv l1 scaleRow
  simp [abs_mul, abs_of_nonneg hc, ← Finset.mul_sum, mul_div_assoc]

/-- Maximum-row TV is represented relationally. -/
def RowTVBound [Fintype β] (K : Kernel α β) (c : Rat) : Prop :=
  ∀ a, tv (K a) ≤ c

instance [Fintype α] [Fintype β] (K : Kernel α β) (c : Rat) :
    Decidable (RowTVBound K c) := by
  unfold RowTVBound; infer_instance

end LadderCompose
