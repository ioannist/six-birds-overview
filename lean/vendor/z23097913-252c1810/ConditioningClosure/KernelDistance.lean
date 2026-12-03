import ConditioningClosure.Basic

open scoped BigOperators

namespace ConditioningClosure

open LadderCompose

universe u v

/-- Total-variation distance between two exact finite rows. -/
def rowDistance [Fintype α] (r s : Row α) : Rat := tv (subRow r s)

@[simp] theorem rowDistance_self [Fintype α] (r : Row α) :
    rowDistance r r = 0 := by
  classical
  simp [rowDistance, tv, l1, subRow]

/-- Total variation separates exact finite rows.  This elementary lemma is
kept in the Project-6 metric layer so later uniqueness statements conclude
equality of probability rows, not merely a zero-valued audit. -/
theorem rowDistance_eq_zero_iff [Fintype α] (r s : Row α) :
    rowDistance r s = 0 ↔ r = s := by
  classical
  constructor
  · intro h
    have hsum : (∑ a, |r a - s a|) = 0 := by
      unfold rowDistance tv l1 subRow at h
      nlinarith
    funext a
    have hterm : |r a - s a| ≤ ∑ b, |r b - s b| := by
      apply Finset.single_le_sum (fun b _ => abs_nonneg (r b - s b))
      simp
    have habs : |r a - s a| = 0 := by
      apply le_antisymm
      · simpa [hsum] using hterm
      · exact abs_nonneg _
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rintro rfl
    exact rowDistance_self r

/-- Extensionality for proof-carrying probability rows. -/
theorem probabilityRow_ext [Fintype α]
    (p q : ProbabilityRow α) (h : p.val = q.val) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- Row distance is nonnegative. -/
theorem rowDistance_nonnegative [Fintype α] (r s : Row α) :
    0 ≤ rowDistance r s :=
  tv_nonnegative _

/-- Total variation between two finite probability rows is at most one. -/
theorem rowDistance_probability_le_one [Fintype α]
    (p q : ProbabilityRow α) : rowDistance p.val q.val ≤ 1 := by
  classical
  unfold rowDistance tv l1 subRow
  have hterm : ∀ a, |p.val a - q.val a| ≤ p.val a + q.val a := by
    intro a
    apply (abs_le).2
    constructor <;> nlinarith [p.nonnegative a, q.nonnegative a]
  calc
    (∑ a, |p.val a - q.val a|) / 2
        ≤ (∑ a, (p.val a + q.val a)) / 2 := by
          apply div_le_div_of_nonneg_right
          · exact Finset.sum_le_sum (fun a _ => hterm a)
          · norm_num
    _ = 1 := by
      rw [Finset.sum_add_distrib]
      change (rowMass p.val + rowMass q.val) / 2 = 1
      rw [p.mass_one, q.mass_one]
      norm_num

/-- Symmetry of the exact finite row metric. -/
theorem rowDistance_symm [Fintype α] (r s : Row α) :
    rowDistance r s = rowDistance s r := by
  classical
  unfold rowDistance tv l1 subRow
  apply congrArg (fun x : Rat => x / 2)
  apply Finset.sum_congr rfl
  intro a ha
  have h : s a - r a = -(r a - s a) := by
    ring
  rw [h, abs_neg]

/-- Triangle inequality for exact finite row distance. -/
theorem rowDistance_triangle [Fintype α] (r s t : Row α) :
    rowDistance r t ≤ rowDistance r s + rowDistance s t := by
  have hrow : subRow r t = addRow (subRow r s) (subRow s t) := by
    funext a
    dsimp [subRow, addRow]
    ring
  unfold rowDistance
  rw [hrow]
  exact tv_add_le _ _

/-- Subtracting the zero row is the original signed row. -/
@[simp] theorem subRow_zeroRow [Fintype α] (r : Row α) :
    subRow r (zeroRow α) = r := by
  funext a
  simp [subRow, zeroRow]

/-- Stochastic post-processing cannot increase row distance. -/
theorem rowDistance_stochastic_right_contraction
    [Fintype α] [Fintype β]
    (r s : Row α) (K : StochasticKernel α β) :
    rowDistance (rowMul r K.val) (rowMul s K.val) ≤ rowDistance r s := by
  unfold rowDistance
  rw [← rowMul_subRow]
  exact tv_stochastic_right_contraction (subRow r s) K

/-- Relational maximum-row kernel distance bound. -/
def KernelDistanceBound [Fintype β]
    (K L : Kernel α β) (κ : Rat) : Prop :=
  ∀ a, rowDistance (K a) (L a) ≤ κ

/-- Computable decision procedure for finite kernel-distance bounds. -/
instance kernelDistanceBoundDecidable
    [Fintype α] [DecidableEq α] [Fintype β]
    (K L : Kernel α β) (κ : Rat) : Decidable (KernelDistanceBound K L κ) := by
  unfold KernelDistanceBound
  infer_instance

/-- Relational distance bound for stochastic kernels. -/
def StochasticKernelDistanceBound [Fintype β]
    (K L : StochasticKernel α β) (κ : Rat) : Prop :=
  KernelDistanceBound K.val L.val κ

/-- Computable decision procedure for finite maximum-row bounds. -/
instance stochasticKernelDistanceBoundDecidable
    [Fintype α] [DecidableEq α] [Fintype β]
    (K L : StochasticKernel α β) (κ : Rat) :
    Decidable (StochasticKernelDistanceBound K L κ) := by
  unfold StochasticKernelDistanceBound KernelDistanceBound
  infer_instance

/-- Exact maximum-row kernel distance, represented by an upper bound and an
attaining row. -/
structure ExactKernelDistance
    {α : Type u} {β : Type v} [Fintype β]
    (K L : Kernel α β) (κ : Rat) where
  upper : KernelDistanceBound K L κ
  witness : α
  attains : rowDistance (K witness) (L witness) = κ

/-- Every rowwise distance bound transports across reversal. -/
theorem kernelDistanceBound_symm
    {α : Type u} {β : Type v} [Fintype β]
    (K L : Kernel α β) (κ : Rat)
    (h : KernelDistanceBound K L κ) : KernelDistanceBound L K κ := by
  intro a
  rw [rowDistance_symm]
  exact h a

/-- Convex mixtures of corresponding kernel rows are bounded by the mixture
of their rowwise total-variation distances. -/
theorem rowDistance_rowMul_same_probability_le_weighted
    {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (μ : ProbabilityRow α) (K L : Kernel α β) :
    rowDistance (rowMul μ.val K) (rowMul μ.val L) ≤
      ∑ a, μ.val a * rowDistance (K a) (L a) := by
  classical
  unfold rowDistance tv l1 subRow rowMul
  have hrewrite : ∀ b,
      (∑ a, μ.val a * K a b) - (∑ a, μ.val a * L a b) =
        ∑ a, μ.val a * (K a b - L a b) := by
    intro b
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    simp [mul_sub]
  simp_rw [hrewrite]
  calc
    (∑ b, |∑ a, μ.val a * (K a b - L a b)|) / 2
        ≤ (∑ b, ∑ a, μ.val a * |K a b - L a b|) / 2 := by
          apply div_le_div_of_nonneg_right
          · apply Finset.sum_le_sum
            intro b hb
            calc
              |∑ a, μ.val a * (K a b - L a b)|
                  ≤ ∑ a, |μ.val a * (K a b - L a b)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ = ∑ a, μ.val a * |K a b - L a b| := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [abs_mul, abs_of_nonneg (μ.nonnegative a)]
          · exact (by decide : (0 : Rat) ≤ 2)
    _ = ∑ a, μ.val a * ((∑ b, |K a b - L a b|) / 2) := by
          rw [Finset.sum_comm]
          simp [Finset.sum_div, Finset.mul_sum, mul_div_assoc]

/-- A maximum-row kernel distance controls the action of the two kernels on
any common probability row. -/
theorem rowDistance_rowMul_le_kernelDistanceBound
    {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (μ : ProbabilityRow α) (K L : Kernel α β) (κ : Rat)
    (h : KernelDistanceBound K L κ) :
    rowDistance (rowMul μ.val K) (rowMul μ.val L) ≤ κ := by
  calc
    rowDistance (rowMul μ.val K) (rowMul μ.val L)
        ≤ ∑ a, μ.val a * rowDistance (K a) (L a) :=
          rowDistance_rowMul_same_probability_le_weighted μ K L
    _ ≤ ∑ a, μ.val a * κ := by
          apply Finset.sum_le_sum
          intro a ha
          exact mul_le_mul_of_nonneg_left (h a) (μ.nonnegative a)
    _ = κ := by
          rw [← Finset.sum_mul]
          change rowMass μ.val * κ = κ
          rw [μ.mass_one]
          simp

/-- Stochastic-kernel wrapper of the common-mixture distance theorem. -/
theorem rowDistance_rowMul_le_stochasticKernelDistanceBound
    {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (μ : ProbabilityRow α) (K L : StochasticKernel α β) (κ : Rat)
    (h : StochasticKernelDistanceBound K L κ) :
    rowDistance (rowMul μ.val K.val) (rowMul μ.val L.val) ≤ κ :=
  rowDistance_rowMul_le_kernelDistanceBound μ K.val L.val κ h

end ConditioningClosure
