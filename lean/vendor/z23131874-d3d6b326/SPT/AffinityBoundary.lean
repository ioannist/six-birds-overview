import SPT.ReversibleStationary
import Mathlib.Tactic.FinCases

namespace SPT

/-- One absorbing state and a disjoint biased three-cycle. -/
noncomputable def hiddenDriveKernel : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 0, 9/10, 1/10;
     0, 1/10, 0, 9/10;
     0, 9/10, 1/10, 0]

def hiddenDriveInitial : Fin 4 → ℝ := ![1, 0, 0, 0]

theorem hiddenDriveKernel_stochastic : Stochastic hiddenDriveKernel := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hiddenDriveKernel]
  · intro i
    fin_cases i <;> norm_num [hiddenDriveKernel, Fin.sum_univ_succ]

theorem hiddenDriveKernel_bidirected : BidirectedSupport hiddenDriveKernel := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [hiddenDriveKernel]

theorem hiddenDriveInitial_nonneg (i : Fin 4) : 0 ≤ hiddenDriveInitial i := by
  fin_cases i <;> norm_num [hiddenDriveInitial]

theorem hiddenDriveInitial_total : (∑ i, hiddenDriveInitial i) = 1 := by
  norm_num [hiddenDriveInitial, Fin.sum_univ_succ]

theorem hiddenDriveInitial_detailedBalance : DetailedBalance hiddenDriveInitial hiddenDriveKernel := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [hiddenDriveInitial, hiddenDriveKernel]

theorem hiddenDriveInitial_stationary : StationaryWeights hiddenDriveInitial hiddenDriveKernel :=
  detailedBalance_stationary hiddenDriveKernel_stochastic hiddenDriveInitial_detailedBalance

/-- Every initialized path arrow is zero, while the unseen component has drive. -/
theorem hiddenDrive_arrow_zero (T : ℕ) :
    finitePathArrow (T + 1) (markovPathWeight hiddenDriveInitial hiddenDriveKernel T) = 0 :=
  detailedBalance_pathArrow_zero hiddenDriveInitial hiddenDriveKernel hiddenDriveInitial_nonneg
    hiddenDriveKernel_stochastic hiddenDriveInitial_detailedBalance T

/-- An actual nonzero three-cycle integral refutes the global converse without
    positive stationary mass. The counterexample uses no one-way support. -/
theorem hiddenDrive_nonzero_affinity :
    ¬ ClosedWalksZero (affinitySupportGraph hiddenDriveKernel) (logAffinity hiddenDriveKernel) := by
  let G := affinitySupportGraph hiddenDriveKernel
  have h12 : G.Adj 1 2 := by
    change ((1 : Fin 4) ≠ 2) ∧ (0 < (9/10 : ℝ)) ∧ (0 < (1/10 : ℝ))
    exact ⟨by decide, by norm_num, by norm_num⟩
  have h23 : G.Adj 2 3 := by
    change ((2 : Fin 4) ≠ 3) ∧ (0 < (9/10 : ℝ)) ∧ (0 < (1/10 : ℝ))
    exact ⟨by decide, by norm_num, by norm_num⟩
  have h31 : G.Adj 3 1 := by
    change ((3 : Fin 4) ≠ 1) ∧ (0 < (9/10 : ℝ)) ∧ (0 < (1/10 : ℝ))
    exact ⟨by decide, by norm_num, by norm_num⟩
  have ha12 : logAffinity hiddenDriveKernel 1 2 = Real.log 9 := by
    rw [logAffinity_eq_log_ratio hiddenDriveKernel h12]
    change Real.log ((9/10 : ℝ) / (1/10)) = Real.log 9
    congr 1
    norm_num
  have ha23 : logAffinity hiddenDriveKernel 2 3 = Real.log 9 := by
    rw [logAffinity_eq_log_ratio hiddenDriveKernel h23]
    change Real.log ((9/10 : ℝ) / (1/10)) = Real.log 9
    congr 1
    norm_num
  have ha31 : logAffinity hiddenDriveKernel 3 1 = Real.log 9 := by
    rw [logAffinity_eq_log_ratio hiddenDriveKernel h31]
    change Real.log ((9/10 : ℝ) / (1/10)) = Real.log 9
    congr 1
    norm_num
  intro hz
  have heq := hz 1 (.cons h12 (.cons h23 (.cons h31 .nil)))
  simp only [walkAffinity, ha12, ha23, ha31, add_zero] at heq
  have hlog : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
  linarith

end SPT
