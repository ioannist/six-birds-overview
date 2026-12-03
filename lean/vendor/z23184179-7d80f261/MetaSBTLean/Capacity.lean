import MetaSBTLean.TraceBound
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Basic

noncomputable section
open Matrix
open scoped ComplexOrder

namespace MetaSBTLean

/-- Maximum of all cell Gram eigenvalues, for nonempty cells and channel indices.
For an orthonormal ambient basis and actual row restrictions this is the paper's η.
The algebraic definition itself does not assert those geometric hypotheses. -/
def spectralLocalization
    {𝕜 b n c : Type*} [RCLike 𝕜] [Fintype b] [Fintype n] [DecidableEq n]
    [Fintype c] [Nonempty n] [Nonempty c] (A : c → Matrix b n 𝕜) : ℝ :=
  (Finset.univ : Finset (c × n)).sup' Finset.univ_nonempty
    (fun x => (isHermitian_conjTranspose_mul_self (A x.1)).eigenvalues x.2)

/-- Maximum of the real traces of the cell Gram matrices. -/
def traceCapacity
    {𝕜 b n c : Type*} [RCLike 𝕜] [Fintype b] [Fintype n]
    [Fintype c] [Nonempty c] (A : c → Matrix b n 𝕜) : ℝ :=
  (Finset.univ : Finset c).sup' Finset.univ_nonempty
    (fun cell => RCLike.re ((A cell)ᴴ * A cell).trace)

/-- Actual finite-max version of the spectral localization/trace inequality. -/
lemma spectralLocalization_le_traceCapacity
    {𝕜 b n c : Type*} [RCLike 𝕜] [Fintype b] [Fintype n] [DecidableEq n]
    [Fintype c] [Nonempty n] [Nonempty c] (A : c → Matrix b n 𝕜) :
    spectralLocalization A ≤ traceCapacity A := by
  classical
  apply Finset.sup'_le
  intro x _
  exact (eigenvalue_gram_le_re_trace (A x.1) x.2).trans
    (Finset.le_sup' (fun cell => RCLike.re ((A cell)ᴴ * A cell).trace)
      (Finset.mem_univ x.1))

/-- Cauchy–Schwarz cell bound with an explicit ambient squared-deviation budget.
The center may be any real number; setting it to the mean gives AC1b. -/
lemma cell_sum_le_centered_l2
    {n : Type*} [Fintype n] (p : n → ℝ) (μ : ℝ) (B : Finset n) :
    ∑ i ∈ B, p i ≤ (B.card : ℝ) * μ +
      Real.sqrt (B.card : ℝ) * Real.sqrt (∑ i, (p i - μ) ^ 2) := by
  classical
  have hcs : ∑ i ∈ B, (p i - μ) ≤
      Real.sqrt (B.card : ℝ) * Real.sqrt (∑ i ∈ B, (p i - μ) ^ 2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt B (fun _ => 1) (fun i => p i - μ)
  have hsub : ∑ i ∈ B, (p i - μ) ^ 2 ≤ ∑ i, (p i - μ) ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun _ _ _ => sq_nonneg _)
  have hmono := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub)
    (Real.sqrt_nonneg (B.card : ℝ))
  have hid : ∑ i ∈ B, (p i - μ) = (∑ i ∈ B, p i) - (B.card : ℝ) * μ := by
    simp [Finset.sum_sub_distrib]
  linarith

/-- Constant diagonals give exact uniform cell sums. -/
lemma cell_sum_of_constant
    {n : Type*} (p : n → ℝ) (μ : ℝ) (B : Finset n)
    (h : ∀ i ∈ B, p i = μ) : ∑ i ∈ B, p i = (B.card : ℝ) * μ := by
  simp [Finset.sum_congr rfl h]

end MetaSBTLean
