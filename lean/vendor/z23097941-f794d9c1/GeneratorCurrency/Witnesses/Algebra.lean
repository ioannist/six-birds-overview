import GeneratorCurrency.Core

namespace GeneratorCurrency.Witnesses

def unit2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
def decay2 : Matrix (Fin 2) (Fin 2) ℚ := !![-1, 0; 0, -1]
def degenerateS : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
def degenerateA : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]

/-- W-D3-4: storage exists but `-I` dissipates it. -/
theorem W_D3_4_dissipation (x : Fin 2 → ℚ) :
    dotProduct (unit2.mulVec x) (decay2.mulVec x) =
      -(x 0 * x 0 + x 1 * x 1) := by
  simp [unit2, decay2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- W-D3-4: `-I` has a strictly negative derivative at `e₁`. -/
theorem W_D3_4_not_conserved :
    dotProduct (unit2.mulVec ![1, 0]) (decay2.mulVec ![1, 0]) ≠ 0 := by
  rw [W_D3_4_dissipation]
  norm_num

/-- W-D3-6: the degenerate quadratic charge is conserved infinitesimally. -/
theorem W_D3_6_conserved (x : Fin 2 → ℚ) :
    dotProduct (degenerateS.mulVec x) (degenerateA.mulVec x) = 0 := by
  simp [degenerateS, degenerateA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- W-D3-6: the conserved form has determinant zero. -/
theorem W_D3_6_degenerate : degenerateS.det = 0 := by
  norm_num [degenerateS, Matrix.det_fin_two]

/-- W-D3-6: no skew matrix represents the generator as `J S_Q`. -/
theorem W_D3_6_no_hamiltonian (J : Matrix (Fin 2) (Fin 2) ℚ) :
    J * degenerateS ≠ degenerateA := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) h
  norm_num [degenerateS, degenerateA, Matrix.mul_apply, Fin.sum_univ_succ] at h11

end GeneratorCurrency.Witnesses
