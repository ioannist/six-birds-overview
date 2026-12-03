import SPT.MarkovPath

namespace SPT

universe u v
variable {Z : Type u} {A : Type v}

/-- Integration against an actual finite pushforward, including empty fibers. -/
theorem finitePush_integral [Fintype Z] [Fintype A] [DecidableEq A]
    (f : Z → A) (ρ : Z → ℝ) (h : A → ℝ) :
    (∑ a, finitePush f ρ a * h a) = ∑ z, ρ z * h (f z) := by
  simp only [finitePush, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (f z)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem sum_three_coordinates [Fintype Z] (F : Z → Z → Z → ℝ) :
    (∑ w : Fin 3 → Z, F (w 0) (w 1) (w 2)) = ∑ x, ∑ y, ∑ z, F x y z := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => Z)).sum_comp
    (fun w => F (w 0) (w 1) (w 2)), Fintype.sum_prod_type]
  change (∑ x, ∑ w : Fin 2 → Z, F x (w 0) (w 1)) = _
  apply Finset.sum_congr rfl
  intro x _
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Z)).sum_comp
    (fun w => F x (w 0) (w 1)), Fintype.sum_prod_type]
  change (∑ y, ∑ w : Fin 1 → Z, F x y (w 0)) = _
  apply Finset.sum_congr rfl
  intro y _
  exact (Equiv.funUnique (Fin 1) Z).sum_comp (F x y)

/-- A lag-two endpoint observable is integrated against the actual three-state
    Markov path law. This supplies a path-to-matrix bridge without lumpability. -/
theorem two_step_path_endpoint_integral [Fintype Z] [DecidableEq Z]
    (ρ : Z → ℝ) (R : Matrix Z Z ℝ) (g h : Z → ℝ) :
    (∑ w : Fin 3 → Z, markovPathWeight ρ R 2 w * g (w 0) * h (w 2)) =
      ∑ x, ρ x * g x * (∑ z, (R ^ 2) x z * h z) := by
  have hw (w : Fin 3 → Z) : markovPathWeight ρ R 2 w =
      ρ (w 0) * R (w 0) (w 1) * R (w 1) (w 2) := by
    simp [markovPathWeight, Fin.prod_univ_succ]
    ring
  simp_rw [hw]
  rw [sum_three_coordinates (fun x y z => ρ x * R x y * R y z * g x * h z)]
  simp only [pow_two, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

end SPT
