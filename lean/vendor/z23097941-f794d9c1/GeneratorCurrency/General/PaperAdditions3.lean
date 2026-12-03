import GeneratorCurrency.General.PaperAdditions2
import GeneratorCurrency.Witnesses.Interconnection

namespace GeneratorCurrency

/-- Quadratic nonnegativity over ℚ, with symmetry specified separately. -/
def QuadraticPositiveSemidefinite {n : Type*} [Fintype n]
    (R : Matrix n n ℚ) : Prop :=
  ∀ v : n → ℚ, 0 ≤ dotProduct v (R.mulVec v)

/-- Strict quadratic positivity over ℚ, without an implicit symmetry premise. -/
def QuadraticPositiveDefinite {n : Type*} [Fintype n]
    (S : Matrix n n ℚ) : Prop :=
  ∀ v : n → ℚ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)

/-- A dissipative extension of D3-D5/D3-D6: drift `(J − R) S`. -/
structure DissipativeSystem (n m : Type*) [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] extends HamiltonianData n where
  R : Matrix n n ℚ
  resistance_symmetric : R.transpose = R
  B : Matrix n m ℚ

def DissipativeSystem.drift {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) : Matrix n n ℚ :=
  (D.J - D.R) * D.S

def DissipativeSystem.output {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) (v : n → ℚ) : m → ℚ :=
  D.B.transpose.mulVec (D.S.mulVec v)

def DissipativeSystem.supply {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (v : n → ℚ) (u : m → ℚ) : ℚ := dotProduct (D.output v) u

def DissipativeSystem.loss {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) (v : n → ℚ) : ℚ :=
  dotProduct v ((D.S * D.R * D.S).mulVec v)

/-- An exact dissipative midpoint equation, retaining the input and both states. -/
structure DissipativeMidpointStep {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) where
  before : n → ℚ
  after : n → ℚ
  input : m → ℚ
  equation : after = before + D.drift.mulVec ((before + after) / 2) + D.B.mulVec input

def DissipativeMidpointStep.midpoint {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : DissipativeSystem n m}
    (s : DissipativeMidpointStep D) : n → ℚ := (s.before + s.after) / 2

private theorem transpose_pair {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℚ) (x y : n → ℚ) :
    dotProduct x (K.mulVec y) = dotProduct (K.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose K.transpose x)

/-- The loss is the resistance quadratic form applied to the storage gradient. -/
theorem DissipativeSystem.loss_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m) (v : n → ℚ) :
    D.loss v = dotProduct (D.S.mulVec v) (D.R.mulVec (D.S.mulVec v)) := by
  unfold loss
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_pair, D.symmetric]

/-- Paper addition 3.1: algebraic supply minus dissipative loss. -/
theorem dissipative_algebraic_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (v : n → ℚ) (u : m → ℚ) :
    dotProduct (D.S.mulVec v) (D.drift.mulVec v + D.B.mulVec u) =
      D.supply v u - D.loss v := by
  rw [DissipativeSystem.drift, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub, T3_3_skew_supply D.J D.skew]
  rw [D.loss_eq]
  have hb : dotProduct (D.S.mulVec v) (D.B.mulVec u) = D.supply v u := by
    unfold DissipativeSystem.supply DissipativeSystem.output
    rw [Matrix.dotProduct_mulVec]
    congr 1
    simpa only [Matrix.transpose_transpose] using
      (Matrix.vecMul_transpose D.B.transpose (D.S.mulVec v))
  rw [hb]
  ring

/-- Paper addition 3.1(a): exact balance for every dissipative midpoint step. -/
theorem dissipative_midpoint_balance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (s : DissipativeMidpointStep D) :
    quadraticStorage D.S s.after - quadraticStorage D.S s.before =
      D.supply s.midpoint s.input - D.loss s.midpoint := by
  rw [quadratic_midpoint_difference D.S D.symmetric]
  have heq : s.after - s.before = D.drift.mulVec s.midpoint + D.B.mulVec s.input := by
    unfold DissipativeMidpointStep.midpoint
    calc
      s.after - s.before =
          (s.before + D.drift.mulVec ((s.before + s.after) / 2) +
            D.B.mulVec s.input) - s.before := congrArg (fun v => v - s.before) s.equation
      _ = _ := by abel
  rw [heq]
  exact dissipative_algebraic_balance D s.midpoint s.input

/-- Paper addition 3.1(b): nonnegative resistance makes every step passive. -/
theorem dissipative_midpoint_passivity {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (hR : QuadraticPositiveSemidefinite D.R) (s : DissipativeMidpointStep D) :
    quadraticStorage D.S s.after - quadraticStorage D.S s.before ≤
      D.supply s.midpoint s.input := by
  rw [dissipative_midpoint_balance]
  have h := hR (D.S.mulVec s.midpoint)
  rw [← D.loss_eq] at h
  linarith

/-- The midpoint at an adjoining pair of states of a time-indexed run. -/
def runMidpoint {n : Type*} (x : ℕ → n → ℚ) (t : ℕ) : n → ℚ :=
  (x t + x (t + 1)) / 2

/-- Paper addition 3.1(c): the exact ledger over any finite run of length `N`. -/
theorem dissipative_finite_ledger {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (x : ℕ → n → ℚ) (u : ℕ → m → ℚ) (N : ℕ)
    (hstep : ∀ t < N, x (t + 1) =
      x t + D.drift.mulVec (runMidpoint x t) + D.B.mulVec (u t)) :
    quadraticStorage D.S (x N) - quadraticStorage D.S (x 0) =
      (∑ t ∈ Finset.range N, D.supply (runMidpoint x t) (u t)) -
      ∑ t ∈ Finset.range N, D.loss (runMidpoint x t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    let s : DissipativeMidpointStep D := ⟨x N, x (N + 1), u N, hstep N (by omega)⟩
    have hlast := dissipative_midpoint_balance D s
    change quadraticStorage D.S (x (N + 1)) - quadraticStorage D.S (x N) =
      D.supply (runMidpoint x N) (u N) - D.loss (runMidpoint x N) at hlast
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Paper addition 3.1(d): persistent midpoint storage forces a supply floor.
No sign assumption on `h₀` is needed. -/
theorem dissipative_persistence_floor {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : DissipativeSystem n m)
    (x : ℕ → n → ℚ) (u : ℕ → m → ℚ) (N : ℕ) (ε h₀ : ℚ)
    (hε : 0 ≤ ε)
    (hcoercive : ∀ v : n → ℚ, ε * dotProduct v (D.S.mulVec v) ≤ D.loss v)
    (hstorage : ∀ t < N, h₀ ≤ quadraticStorage D.S (runMidpoint x t))
    (hstep : ∀ t < N, x (t + 1) =
      x t + D.drift.mulVec (runMidpoint x t) + D.B.mulVec (u t)) :
    quadraticStorage D.S (x N) - quadraticStorage D.S (x 0) + 2 * ε * h₀ * N ≤
      ∑ t ∈ Finset.range N, D.supply (runMidpoint x t) (u t) := by
  have hlower : ∀ t ∈ Finset.range N, 2 * ε * h₀ ≤ D.loss (runMidpoint x t) := by
    intro t ht
    have he := mul_le_mul_of_nonneg_left (hstorage t (Finset.mem_range.mp ht)) hε
    have hc := hcoercive (runMidpoint x t)
    unfold quadraticStorage at he
    linarith
  have hsum := Finset.sum_le_sum hlower
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hledger := dissipative_finite_ledger D x u N hstep
  nlinarith

/-- Paper addition 3.1(e): arbitrary ports on the two-dimensional decay system. -/
def decayDissipativeSystem {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix (Fin 2) m ℚ) : DissipativeSystem (Fin 2) m where
  S := 1
  J := 0
  symmetric := Matrix.transpose_one
  skew := by simp [IsSkew]
  R := 1
  resistance_symmetric := Matrix.transpose_one
  B := B

theorem decayDissipativeSystem_drift {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix (Fin 2) m ℚ) : (decayDissipativeSystem B).drift = -1 := by
  simp [DissipativeSystem.drift, decayDissipativeSystem]

/-- Paper addition 3.1(e): `A = −I` satisfies the exact balance and passivity. -/
theorem decay_midpoint_balance_and_passivity {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix (Fin 2) m ℚ) (s : DissipativeMidpointStep (decayDissipativeSystem B)) :
    (quadraticStorage 1 s.after - quadraticStorage 1 s.before =
      dotProduct (B.transpose.mulVec s.midpoint) s.input - dotProduct s.midpoint s.midpoint) ∧
    (quadraticStorage 1 s.after - quadraticStorage 1 s.before ≤
      dotProduct (B.transpose.mulVec s.midpoint) s.input) := by
  have hb := dissipative_midpoint_balance (decayDissipativeSystem B) s
  have hR : QuadraticPositiveSemidefinite (decayDissipativeSystem B).R := by
    intro v
    simpa [decayDissipativeSystem, dotProduct, Fin.sum_univ_two] using
      add_nonneg (mul_self_nonneg (v 0)) (mul_self_nonneg (v 1))
  have hp := dissipative_midpoint_passivity (decayDissipativeSystem B) hR s
  simpa [DissipativeSystem.supply, DissipativeSystem.output, DissipativeSystem.loss,
    decayDissipativeSystem] using And.intro hb hp

/-- Paper addition 3.2: a nonsingular conserved form equates the two Cayley
determinants. Symmetry of the conserved form is not needed here. -/
theorem cayley_determinants_eq {n : Type*} [Fintype n] [DecidableEq n]
    (S A : Matrix n n ℚ) (hS : S.det ≠ 0)
    (hA : A.transpose * S + S * A = 0) :
    (1 + (1 / 2 : ℚ) • A).det = (cayleyDenominator A).det := by
  have hSA : S * A = -(A.transpose * S) := eq_neg_of_add_eq_zero_right hA
  have hconj : S * (1 + (1 / 2 : ℚ) • A) = (cayleyDenominator A).transpose * S := by
    simp only [cayleyDenominator, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, mul_add, mul_one, sub_mul, one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hSA, smul_neg]
    simp only [sub_eq_add_neg]
  have hd := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  rw [mul_comm (cayleyDenominator A).det S.det] at hd
  exact mul_left_cancel₀ hS hd

/-- Paper addition 3.2: the numerator receipt is automatic for an existing step. -/
theorem CayleyStep.automatic_numerator_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (S : Matrix n n ℚ) (hS : S.det ≠ 0)
    (hA : C.A.transpose * S + S * C.A = 0) :
    (1 + (1 / 2 : ℚ) • C.A).det ≠ 0 := by
  rw [cayley_determinants_eq S C.A hS hA]
  exact C.invertible

/-- Paper addition 3.2: the Cayley matrix is a unit whenever the step exists. -/
theorem CayleyStep.automatic_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (S : Matrix n n ℚ) (hS : S.det ≠ 0)
    (hA : C.A.transpose * S + S * C.A = 0) : IsUnit C.matrix := by
  apply (Matrix.isUnit_iff_isUnit_det C.matrix).mpr
  rw [CayleyStep.matrix, Matrix.det_mul]
  exact ((cayleyDenominator C.A).isUnit_nonsing_inv_det
    (isUnit_iff_ne_zero.mpr C.invertible)).mul
      (isUnit_iff_ne_zero.mpr (C.automatic_numerator_nonzero S hS hA))

/-- Paper addition 3.2: integer powers give the automatic ℤ-action. -/
noncomputable def CayleyStep.automaticActionInt {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (S : Matrix n n ℚ) (hS : S.det ≠ 0)
    (hA : C.A.transpose * S + S * C.A = 0) : TemporalAction ℤ (n → ℚ) :=
  C.actionInt (C.automatic_numerator_nonzero S hS hA)

/-- Paper addition 3.3: positive quadratic storage excludes a denominator kernel.
The proof uses precisely quadratic positivity; no symmetry assumption is added. -/
theorem positiveStorage_cayley_denominator_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (hS : QuadraticPositiveDefinite S) (hJ : IsSkew J) :
    (cayleyDenominator (J * S)).det ≠ 0 := by
  have hker : ∀ v : n → ℚ, (cayleyDenominator (J * S)).mulVec v = 0 → v = 0 := by
    intro v hv
    have heq : v = (1 / 2 : ℚ) • J.mulVec (S.mulVec v) := by
      simpa only [cayleyDenominator, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] using hv
    have hz : dotProduct v (S.mulVec v) = 0 := by
      calc
        dotProduct v (S.mulVec v) =
            dotProduct ((1 / 2 : ℚ) • J.mulVec (S.mulVec v)) (S.mulVec v) :=
          congrArg (fun z => dotProduct z (S.mulVec v)) heq
        _ = 0 := by
          rw [smul_dotProduct, dotProduct_comm, T3_3_skew_supply J hJ]
          simp
    by_contra hv0
    have hp := hS v hv0
    rw [hz] at hp
    exact lt_irrefl _ hp
  have hinj : Function.Injective (cayleyDenominator (J * S)).mulVec := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, hvw, sub_self]
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- Paper addition 3.3: the numerator is nonsingular by applying the same proof to `−J`. -/
theorem positiveStorage_cayley_numerator_nonzero {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (hS : QuadraticPositiveDefinite S) (hJ : IsSkew J) :
    (1 + (1 / 2 : ℚ) • (J * S)).det ≠ 0 := by
  have hneg : IsSkew (-J) := by
    change J.transpose = -J at hJ
    simp only [IsSkew, Matrix.transpose_neg, hJ, neg_neg]
  simpa [cayleyDenominator, neg_mul, smul_neg] using
    positiveStorage_cayley_denominator_nonzero S (-J) hS hneg

/-- Paper addition 3.3: every such Hamiltonian generator has a Cayley step. -/
def positiveStorageCayleyStep {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (hS : QuadraticPositiveDefinite S) (hJ : IsSkew J) :
    CayleyStep n := ⟨J * S, positiveStorage_cayley_denominator_nonzero S J hS hJ⟩

/-- Paper addition 3.3: its Cayley matrix is invertible. -/
theorem positiveStorageCayleyStep_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (hS : QuadraticPositiveDefinite S) (hJ : IsSkew J) :
    IsUnit (positiveStorageCayleyStep S J hS hJ).matrix := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [CayleyStep.matrix, Matrix.det_mul]
  exact ((cayleyDenominator (J * S)).isUnit_nonsing_inv_det
    (isUnit_iff_ne_zero.mpr (positiveStorage_cayley_denominator_nonzero S J hS hJ))).mul
      (isUnit_iff_ne_zero.mpr (positiveStorage_cayley_numerator_nonzero S J hS hJ))

/-- Paper addition 3.3: the positive-storage Cayley step acts at all integer times. -/
noncomputable def positiveStorageActionInt {n : Type*} [Fintype n] [DecidableEq n]
    (S J : Matrix n n ℚ) (hS : QuadraticPositiveDefinite S) (hJ : IsSkew J) :
    TemporalAction ℤ (n → ℚ) :=
  (positiveStorageCayleyStep S J hS hJ).actionInt
    (positiveStorage_cayley_numerator_nonzero S J hS hJ)

/-- Paper addition 3.3: the actual T3.3 counterexample storage is indefinite. -/
theorem determinant_counterexample_storage_not_positiveDefinite :
    ¬ QuadraticPositiveDefinite Witnesses.splitS := by
  intro h
  have hv : (![0, 1] : Fin 2 → ℚ) ≠ 0 := by
    intro hz
    have := congrFun hz 1
    norm_num at this
  have hp := h ![0, 1] hv
  norm_num [Witnesses.splitS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hp

/-- The unary relation consisting of the image of ℕ in ℤ. -/
def integerNaturals : Set ℤ := Set.range (fun n : ℕ => (n : ℤ))

theorem mem_integerNaturals_iff (z : ℤ) : z ∈ integerNaturals ↔ 0 ≤ z := by
  constructor
  · rintro ⟨n, rfl⟩
    exact Int.natCast_nonneg n
  · intro hz
    exact ⟨z.toNat, Int.toNat_of_nonneg hz⟩

/-- Paper addition 3.4: on an infinite carrier, a preserving bijection need not
have a preserving inverse. This is a statement about a plain unary set relation. -/
theorem infinite_preserving_bijection_inverse_counterexample :
    Function.Bijective (_root_.Equiv.addRight (1 : ℤ)) ∧
    Set.MapsTo (_root_.Equiv.addRight (1 : ℤ)) integerNaturals integerNaturals ∧
    ¬ Set.MapsTo (_root_.Equiv.addRight (1 : ℤ)).symm integerNaturals integerNaturals := by
  refine ⟨(_root_.Equiv.addRight (1 : ℤ)).bijective, ?_, ?_⟩
  · intro z hz
    rw [mem_integerNaturals_iff] at hz ⊢
    change 0 ≤ z + 1
    omega
  · intro h
    have hzero : (0 : ℤ) ∈ integerNaturals := ⟨0, rfl⟩
    have hbad := h hzero
    rw [mem_integerNaturals_iff] at hbad
    norm_num [_root_.Equiv.addRight_symm_apply] at hbad

end GeneratorCurrency
