import Mathlib

namespace Sbtq.Contextuality

/-- The Peres--Mermin square on two qubits, in computational order 00,01,10,11.
    Rows are (XI, IX, XX), (IZ, ZI, ZZ), (XZ, ZX, YY).
    All nine matrices have real entries, including the tensor product YY. -/
def observable : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun r c => match r.val, c.val with
  | 0, 0 => !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
  | 0, 1 => !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]
  | 0, 2 => !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]
  | 1, 0 => !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]
  | 1, 1 => !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
  | 1, 2 => !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
  | 2, 0 => !![0,0,1,0; 0,0,0,-1; 1,0,0,0; 0,-1,0,0]
  | 2, 1 => !![0,1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,-1,0]
  | _, _ => !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0]

/-- Each observable is Hermitian. -/
theorem observable_hermitian (r c : Fin 3) : (observable r c).IsHermitian := by
  change (observable r c).conjTranspose = observable r c
  ext i j
  fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.conjTranspose_apply]

set_option maxHeartbeats 2000000 in
-- Exhaustive entry computations over all nine four-dimensional matrices.
/-- Each observable is an involution, so measurement values are ±1. -/
theorem observable_sq (r c : Fin 3) : observable r c * observable r c = 1 := by
  ext i j
  fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.ext_iff]

set_option maxHeartbeats 2000000 in
-- Exhaustive entry computations over all row pairs and matrix coordinates.
/-- Each row is a commuting measurement context. -/
theorem row_commute (r a b : Fin 3) : Commute (observable r a) (observable r b) := by
  change observable r a * observable r b = observable r b * observable r a
  ext i j
  fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
-- Exhaustive entry computations over all column pairs and matrix coordinates.
/-- Each column is a commuting measurement context. -/
theorem column_commute (c a b : Fin 3) : Commute (observable a c) (observable b c) := by
  change observable a c * observable b c = observable b c * observable a c
  ext i j
  fin_cases c <;> fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.mul_apply, Fin.sum_univ_succ]

theorem row_product (r : Fin 3) : observable r 0 * observable r 1 * observable r 2 = 1 := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.ext_iff]

theorem column_product (c : Fin 3) :
    observable 0 c * observable 1 c * observable 2 c = if c = 2 then -1 else 1 := by
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.ext_iff]

/-- Product preservation in the six commuting contexts cannot be satisfied by
    one context-independent scalar assignment. Even arbitrary integer values
    cannot satisfy these equations, hence in particular ±1 values cannot. -/
theorem no_global_assignment (v : Fin 3 → Fin 3 → ℤ)
    (rows : ∀ r, v r 0 * v r 1 * v r 2 = 1)
    (cols : ∀ c, v 0 c * v 1 c * v 2 c = if c = 2 then -1 else 1) : False := by
  have hrows :
      (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) *
        (v 2 0 * v 2 1 * v 2 2) = 1 := by rw [rows, rows, rows]; norm_num
  have hcols :
      (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) *
        (v 0 2 * v 1 2 * v 2 2) = -1 := by norm_num [cols, Fin.ext_iff]
  have heq :
      (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) *
        (v 2 0 * v 2 1 * v 2 2) =
      (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) *
        (v 0 2 * v 1 2 * v 2 2) := by ring
  rw [hrows, hcols] at heq
  norm_num at heq

end Sbtq.Contextuality
