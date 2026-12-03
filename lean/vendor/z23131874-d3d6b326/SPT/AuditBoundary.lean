import SPT.MarkovPath

namespace SPT

/-- A reversible, strictly positive two-state kernel. -/
noncomputable def uniformBoolKernel : Matrix Bool Bool ℝ := fun _ _ => 1 / 2

theorem uniformBoolKernel_stochastic : Stochastic uniformBoolKernel := by
  constructor
  · intro i j
    norm_num [uniformBoolKernel]
  · intro i
    norm_num [uniformBoolKernel, Fintype.sum_bool]

theorem uniformBoolKernel_detailedBalance :
    DetailedBalance (fun _ : Bool => (1 : ℝ) / 2) uniformBoolKernel := by
  intro i j
  rfl

noncomputable def biasedBoolInitial (b : Bool) : ℝ := if b then 1 / 10 else 9 / 10

theorem biasedBoolInitial_positive (b : Bool) : 0 < biasedBoolInitial b := by
  cases b <;> norm_num [biasedBoolInitial]

theorem biasedBoolInitial_total : (∑ b, biasedBoolInitial b) = 1 := by
  norm_num [biasedBoolInitial, Fintype.sum_bool]

/-- A genuine finite boundary arrow for a reversible kernel: drive is not
    necessary away from stationary initialization. -/
theorem reversible_boundary_arrow_nonzero :
    finitePathArrow 2 (markovPathWeight biasedBoolInitial uniformBoolKernel 1) ≠ 0 := by
  intro hz
  have hDB := (one_step_pathArrow_zero_iff biasedBoolInitial uniformBoolKernel
    (fun b => (biasedBoolInitial_positive b).le) uniformBoolKernel_stochastic).mp hz
  have h := hDB false true
  norm_num [biasedBoolInitial, uniformBoolKernel] at h

theorem reversible_boundary_arrow_finite :
    finitePathArrow 2 (markovPathWeight biasedBoolInitial uniformBoolKernel 1) ≠ ⊤ := by
  apply (finiteKL_ne_top_iff _ _).mpr
  intro w hw
  have hpos : 0 < markovPathWeight biasedBoolInitial uniformBoolKernel 1
      (pathReverse 2 w) := by
    apply mul_pos (biasedBoolInitial_positive _)
    apply Finset.prod_pos
    intro i _
    norm_num [uniformBoolKernel]
  exact False.elim ((ne_of_gt hpos) hw)

/-- Bidirected positive transition support alone does not guarantee finite KL.
    An initial zero at the terminal state makes reversal singular. -/
theorem bidirected_kernel_singular_initial_arrow :
    finitePathArrow 2
      (markovPathWeight (fun b : Bool => if b then 0 else 1) uniformBoolKernel 1) = ⊤ := by
  apply finiteKL_of_not_supported
  intro hs
  have h := hs ![false, true] (by simp [markovPathWeight, pathReverse])
  norm_num [markovPathWeight, uniformBoolKernel] at h

end SPT
