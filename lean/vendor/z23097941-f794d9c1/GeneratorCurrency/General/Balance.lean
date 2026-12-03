import GeneratorCurrency.General.Interconnection
import Mathlib.Tactic

namespace GeneratorCurrency

private theorem symmetric_pair {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hS : S.transpose = S) (x y : n → ℚ) :
    dotProduct x (S.mulVec y) = dotProduct y (S.mulVec x) := by
  calc
    dotProduct x (S.mulVec y) = dotProduct (S.transpose.mulVec x) y := by
      rw [Matrix.dotProduct_mulVec]
      congr 1
      simpa only [Matrix.transpose_transpose] using
        (Matrix.vecMul_transpose S.transpose x)
    _ = dotProduct y (S.mulVec x) := by rw [hS, dotProduct_comm]

theorem T2_1_pair_zero {n : Type*} [Fintype n] [DecidableEq n]
    (S A : Matrix n n ℚ) (hS : S.transpose = S)
    (hA : A.transpose * S + S * A = 0) (x : n → ℚ) :
    dotProduct (S.mulVec x) (A.mulVec x) = 0 := by
  have hK : IsSkew (S * A) := by
    unfold IsSkew
    rw [Matrix.transpose_mul, hS]
    exact eq_neg_of_add_eq_zero_left hA
  calc
    dotProduct (S.mulVec x) (A.mulVec x) =
        dotProduct x (S.mulVec (A.mulVec x)) := by
          rw [dotProduct_comm]
          exact symmetric_pair S hS (A.mulVec x) x
    _ = dotProduct x ((S * A).mulVec x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := T3_3_skew_supply (S * A) hK x

/-- D3-T3.1: the algebraic boundary identity for any Hamiltonian open system. -/
theorem T3_1_algebraic_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    (x : n → ℚ) (u : m → ℚ) :
    dotProduct (D.S.mulVec x)
      (D.generator.mulVec x + D.B.mulVec u) =
      dotProduct (D.B.transpose.mulVec (D.S.mulVec x)) u := by
  rw [dotProduct_add]
  have hzero := T2_1_pair_zero D.S D.generator D.symmetric
    (T2_1_generator_identity D.S D.J D.symmetric D.skew) x
  rw [hzero, zero_add]
  rw [Matrix.dotProduct_mulVec]
  congr 1
  simpa only [Matrix.transpose_transpose] using
    (Matrix.vecMul_transpose D.B.transpose (D.S.mulVec x))


/-- Polarization: the midpoint gradient pairs with the finite state change. -/
theorem quadratic_midpoint_difference {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (hS : S.transpose = S)
    (x y : n → ℚ) :
    quadraticStorage S y - quadraticStorage S x =
      dotProduct (S.mulVec ((x + y) / 2)) (y - x) := by
  have hm : ((x + y) / 2 : n → ℚ) = (1 / 2 : ℚ) • (x + y) := by
    ext i
    simp [Pi.add_apply, Pi.div_apply, Pi.smul_apply]
    ring
  rw [hm, Matrix.mulVec_smul, Matrix.mulVec_add]
  simp only [smul_dotProduct, dotProduct_sub, add_dotProduct]
  have hcross := symmetric_pair S hS x y
  unfold quadraticStorage
  rw [dotProduct_comm (S.mulVec x) y,
      dotProduct_comm (S.mulVec y) x,
      dotProduct_comm (S.mulVec y) y, dotProduct_comm (S.mulVec x) x]
  dsimp only [smul_eq_mul]
  linear_combination (1 / 2 : ℚ) * hcross


/-- D3-T3.2: every exact midpoint step has the declared supply balance. -/
theorem T3_2_midpoint_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    (s : MidpointStep D) :
    quadraticStorage D.S s.after - quadraticStorage D.S s.before = s.supply := by
  rw [quadratic_midpoint_difference D.S D.symmetric]
  have heq : s.after - s.before =
      D.generator.mulVec s.midpoint + D.B.mulVec s.input := by
    unfold MidpointStep.midpoint
    calc
      s.after - s.before =
          (s.before + D.generator.mulVec ((s.before + s.after) / 2) +
            D.B.mulVec s.input) - s.before :=
        congrArg (fun v => v - s.before) s.equation
      _ = D.generator.mulVec ((s.before + s.after) / 2) +
            D.B.mulVec s.input := by abel
  rw [heq]
  exact T3_1_algebraic_balance D s.midpoint s.input

universe u v

/-- D3-T3.2: finite runs retain all adjoining-state equations. -/
inductive MidpointRun {n : Type u} {m : Type v} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m) :
    (n → ℚ) → (n → ℚ) → Type (max u v) where
  | nil (x : n → ℚ) : MidpointRun D x x
  | cons (s : MidpointStep D) {z : n → ℚ}
      (tail : MidpointRun D s.after z) : MidpointRun D s.before z

/-- The supplies of every step in a finite midpoint run. -/
def MidpointRun.supplies {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : OpenSystem n m}
    {x z : n → ℚ} : MidpointRun D x z → List ℚ
  | .nil _ => []
  | .cons s tail => s.supply :: tail.supplies

/-- D3-T3.2: the ledger telescopes over every finite midpoint run. -/
theorem T3_2_finite_ledger {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m)
    {x z : n → ℚ} (r : MidpointRun D x z) :
    quadraticStorage D.S z - quadraticStorage D.S x = r.supplies.sum := by
  induction r with
  | nil x => simp [MidpointRun.supplies]
  | cons s tail ih =>
      simp only [MidpointRun.supplies, List.sum_cons]
      have hs := T3_2_midpoint_balance D s
      linarith

end GeneratorCurrency
