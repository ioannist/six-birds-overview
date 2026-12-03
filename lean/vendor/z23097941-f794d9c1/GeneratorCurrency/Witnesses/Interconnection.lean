import GeneratorCurrency.Witnesses.Algebra

namespace GeneratorCurrency.Witnesses

def splitS : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
def strongK : Matrix (Fin 2) (Fin 2) ℚ := !![0, 2; -2, 0]
def zeroJ : Matrix (Fin 2) (Fin 2) ℚ := 0
def closedA : Matrix (Fin 2) (Fin 2) ℚ := !![0, -2; -2, 0]
def skew3 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 2, -1; -2, 0, 3; 1, -3, 0]

/-- D3-T3.3: the oracle's three-port skew interconnection cancels identically. -/
theorem T3_3_skew_three_supply (y : Fin 3 → ℚ) :
    dotProduct y (skew3.mulVec y) = 0 := by
  simp [skew3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- D3-T3.3: adding a symmetric identity breaks universal cancellation. -/
theorem T3_3_non_skew_three :
    dotProduct ![(1 : ℚ), 0, 0]
      ((skew3 + (1 : Matrix (Fin 3) (Fin 3) ℚ)).mulVec ![1, 0, 0]) ≠ 0 := by
  norm_num [skew3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- D3-T3.3: the declared interconnection is skew. -/
theorem T3_3_strongK_skew : IsSkew strongK := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- D3-T3.3: the uncoupled open midpoint step is solvable. -/
theorem T3_3_open_invertible :
    (cayleyDenominator (zeroJ * splitS)).det ≠ 0 := by
  norm_num [cayleyDenominator, zeroJ, splitS, Matrix.det_fin_two]

/-- D3-T3.3: skew closure can destroy midpoint solvability. -/
theorem T3_3_closed_generator :
    (zeroJ + unit2 * strongK * unit2.transpose) * splitS = closedA := by
  have hu : unit2.transpose = unit2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zeroJ, unit2, strongK, splitS, closedA,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- D3-T3.3: the determinant of the closed midpoint denominator is zero. -/
theorem T3_3_determinant_counterexample :
    (cayleyDenominator ((zeroJ + unit2 * strongK * unit2.transpose) * splitS)).det = 0 := by
  rw [T3_3_closed_generator]
  norm_num [cayleyDenominator, closedA, Matrix.det_fin_two]

end GeneratorCurrency.Witnesses
