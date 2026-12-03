import GeneratorCurrency.General.Balance
import Mathlib.Tactic

namespace GeneratorCurrency

private def cayleyNumerator {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) : Matrix n n ℚ := 1 + (1 / 2 : ℚ) • A

private theorem cayley_polarization {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℚ) :
    (cayleyNumerator A).transpose * S * cayleyNumerator A -
      (cayleyDenominator A).transpose * S * cayleyDenominator A =
      A.transpose * S + S * A := by
  let B := (1 / 2 : ℚ) • A
  have hring :
      (1 + B.transpose) * S * (1 + B) -
        (1 - B.transpose) * S * (1 - B) =
        (B.transpose * S + S * B) + (B.transpose * S + S * B) := by
    noncomm_ring
  change (1 + B).transpose * S * (1 + B) -
      (1 - B).transpose * S * (1 - B) = A.transpose * S + S * A
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one]
  rw [hring]
  simp [B, Matrix.transpose_smul, ← smul_add]
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply]
  ring

private theorem cayley_commute {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) :
    cayleyDenominator A * cayleyNumerator A =
      cayleyNumerator A * cayleyDenominator A := by
  let B := (1 / 2 : ℚ) • A
  change (1 - B) * (1 + B) = (1 + B) * (1 - B)
  noncomm_ring


/-- D3-T2.4/CD-11: Cayley isometry is equivalent to the infinitesimal
conservation identity under exactly the denominator invertibility receipt. -/
theorem T2_4_cayley_iff {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (S : Matrix n n ℚ) :
    C.matrix.transpose * S * C.matrix = S ↔
      C.A.transpose * S + S * C.A = 0 := by
  let M := cayleyDenominator C.A
  let N := cayleyNumerator C.A
  let Φ := C.matrix
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr C.invertible
  have hmi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have him : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hcomm : M * N = N * M := cayley_commute C.A
  have hΦM : Φ * M = N := by
    change (M⁻¹ * N) * M = N
    calc
      (M⁻¹ * N) * M = M⁻¹ * (N * M) := by rw [Matrix.mul_assoc]
      _ = M⁻¹ * (M * N) := by rw [hcomm]
      _ = (M⁻¹ * M) * N := by rw [Matrix.mul_assoc]
      _ = N := by rw [him, one_mul]
  have htmi : (M⁻¹).transpose * M.transpose = 1 := by
    rw [← Matrix.transpose_mul, hmi, Matrix.transpose_one]
  have hcancel (X : Matrix n n ℚ) :
      (M⁻¹).transpose * (M.transpose * X * M) * M⁻¹ = X := by
    calc
      (M⁻¹).transpose * (M.transpose * X * M) * M⁻¹ =
          ((M⁻¹).transpose * M.transpose) * X * (M * M⁻¹) := by
        simp [Matrix.mul_assoc]
      _ = X := by rw [htmi, hmi]; simp
  have hcongr : Φ.transpose * S * Φ = S ↔
      N.transpose * S * N = M.transpose * S * M := by
    rw [← hΦM, Matrix.transpose_mul]
    constructor
    · intro h
      calc
        M.transpose * Φ.transpose * S * (Φ * M) =
            M.transpose * (Φ.transpose * S * Φ) * M := by
          simp [Matrix.mul_assoc]
        _ = M.transpose * S * M := by rw [h]
    · intro h
      have hh : M.transpose * (Φ.transpose * S * Φ) * M =
          M.transpose * S * M := by simpa [Matrix.mul_assoc] using h
      have hh' := congrArg (fun X : Matrix n n ℚ =>
        (M⁻¹).transpose * X * M⁻¹) hh
      simpa [hcancel] using hh'
  rw [hcongr]
  have hp := cayley_polarization C.A S
  rw [← hp]
  exact sub_eq_zero.symm


/-- D3-T2.4: a Cayley isometry conserves the quadratic storage at every step. -/
theorem T2_4_storage_conserved {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (S : Matrix n n ℚ)
    (hA : C.A.transpose * S + S * C.A = 0) (x : n → ℚ) :
    quadraticStorage S (C.matrix.mulVec x) = quadraticStorage S x := by
  have hΦ := (T2_4_cayley_iff C S).mpr hA
  unfold quadraticStorage
  congr 1
  calc
    dotProduct (C.matrix.mulVec x) (S.mulVec (C.matrix.mulVec x)) =
        dotProduct x (C.matrix.transpose.mulVec
          (S.mulVec (C.matrix.mulVec x))) := by
      simpa only [Matrix.vecMul_transpose] using
        (Matrix.dotProduct_mulVec x C.matrix.transpose
          (S.mulVec (C.matrix.mulVec x))).symm
    _ = dotProduct x ((C.matrix.transpose * S * C.matrix).mulVec x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = dotProduct x (S.mulVec x) := by rw [hΦ]


/-- D3-T2.4: every `S`-isometry away from eigenvalue `-1` is the Cayley
step of an explicitly constructed infinitesimally conserving generator. -/
theorem T2_4_converse_construction {n : Type*} [Fintype n] [DecidableEq n]
    (Φ S : Matrix n n ℚ)
    (hΦ : Φ.transpose * S * Φ = S)
    (hplus : (1 + Φ).det ≠ 0) :
    ∃ C : CayleyStep n,
      C.A = (2 : ℚ) • ((Φ - 1) * (Φ + 1)⁻¹) ∧
      C.matrix = Φ ∧
      C.A.transpose * S + S * C.A = 0 := by
  let P := Φ + 1
  let D := Φ - 1
  let Q := D * P⁻¹
  let A := Q + Q
  have hPdet : P.det ≠ 0 := by simpa [P, add_comm] using hplus
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hu
  have hQP : Q * P = D := by
    simp [Q, Matrix.mul_assoc, hPi]
  have hhalf : (1 / 2 : ℚ) • A = Q := by
    ext i j
    simp [A, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hMP : cayleyDenominator A * P = (2 : ℚ) • (1 : Matrix n n ℚ) := by
    rw [cayleyDenominator, hhalf]
    have h : (1 - Q) * P = P - D := by
      rw [sub_mul, one_mul, hQP]
    rw [h]
    dsimp [P, D]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    ring
  have hright : cayleyDenominator A * ((1 / 2 : ℚ) • P) = 1 := by
    rw [Matrix.mul_smul, hMP]
    ext i j
    simp [Matrix.smul_apply]
  have hdet : (cayleyDenominator A).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse hright
  let C : CayleyStep n := ⟨A, hdet⟩
  have hN : cayleyNumerator A = cayleyDenominator A * Φ := by
    have hQΦ : Q * Φ + Q = Φ - 1 := by
      calc
        Q * Φ + Q = Q * (Φ + 1) := by noncomm_ring
        _ = D := by simpa [P] using hQP
        _ = Φ - 1 := rfl
    change 1 + (1 / 2 : ℚ) • A =
      (1 - (1 / 2 : ℚ) • A) * Φ
    rw [hhalf]
    apply eq_of_sub_eq_zero
    have : (1 + Q) - ((1 - Q) * Φ) =
        -(Φ - 1 - (Q * Φ + Q)) := by noncomm_ring
    rw [this, hQΦ]
    simp
  have hC : C.matrix = Φ := by
    change (cayleyDenominator A)⁻¹ *
      (1 + (1 / 2 : ℚ) • A) = Φ
    change (cayleyDenominator A)⁻¹ * cayleyNumerator A = Φ
    rw [hN, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (cayleyDenominator A)
        (isUnit_iff_ne_zero.mpr hdet), one_mul]
  refine ⟨C, ?_, hC, ?_⟩
  · change A = (2 : ℚ) • ((Φ - 1) * (Φ + 1)⁻¹)
    ext i j
    simp [A, Q, D, P, Matrix.add_apply, Matrix.smul_apply]
    ring
  · exact (T2_4_cayley_iff C S).mp (by rw [hC]; exact hΦ)


/-- D3-T2.4: storage is conserved at every natural-time Cayley iterate. -/
theorem T2_4_natural_action_conserved {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (S : Matrix n n ℚ)
    (hA : C.A.transpose * S + S * C.A = 0)
    (t : ℕ) (x : n → ℚ) :
    quadraticStorage S ((C.actionNat).run t x) = quadraticStorage S x := by
  induction t generalizing x with
  | zero => simp [CayleyStep.actionNat]
  | succ t ih =>
      change quadraticStorage S ((C.matrix ^ (t + 1)).mulVec x) = _
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      change quadraticStorage S ((C.actionNat).run t (C.matrix.mulVec x)) = _
      rw [ih (C.matrix.mulVec x), T2_4_storage_conserved C S hA]

end GeneratorCurrency
