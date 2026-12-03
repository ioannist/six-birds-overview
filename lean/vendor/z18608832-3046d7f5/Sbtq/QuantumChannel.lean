import Sbtq.QuantumDephase

open scoped BigOperators ComplexOrder

namespace Sbtq

/-- Dephasing preserves the trace, independently of positivity. -/
theorem trace_dephase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix.trace (dephase A) = Matrix.trace A := by
  simp [dephase, Matrix.trace]

/-- Dephasing maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem dephase_posSemidef {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : (dephase A).PosSemidef := by
  exact Matrix.PosSemidef.diagonal (fun _ => hA.diag_nonneg)

/-- Pinching by record labels retains all coherence inside each record block. -/
def recordPinch {ι X : Type*} [DecidableEq X] (f : ι → X)
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if f i = f j then A i j else 0

/-- The orthogonal projector onto one record block. -/
def recordProjector {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (f : ι → X) (x : X) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => if f i = x then 1 else 0)

theorem recordProjector_selfAdjoint {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (f : ι → X) (x : X) : (recordProjector f x).conjTranspose = recordProjector f x := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [recordProjector, Matrix.conjTranspose_apply]
  · simp [recordProjector, Matrix.conjTranspose_apply, hij, Ne.symm hij]

/-- Exact Kraus formula; no positivity or channel axiom is assumed. -/
theorem recordPinch_eq_sum {ι X : Type*} [Fintype ι] [Fintype X]
    [DecidableEq ι] [DecidableEq X] (f : ι → X) (A : Matrix ι ι ℂ) :
    recordPinch f A = ∑ x : X, recordProjector f x * A * (recordProjector f x).conjTranspose := by
  simp_rw [recordProjector_selfAdjoint]
  ext i j
  simp only [Matrix.sum_apply, recordProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : f i = f j
  · simp [recordPinch, ← h]
  · simp [recordPinch, h]

/-- Finite pinching preserves positivity, including arbitrary block sizes. -/
theorem recordPinch_posSemidef {ι X : Type*} [Finite ι] [Finite X]
    [DecidableEq X] (f : ι → X) (A : Matrix ι ι ℂ)
    (hA : A.PosSemidef) : (recordPinch f A).PosSemidef := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite X
  rw [recordPinch_eq_sum]
  exact Matrix.posSemidef_sum _ (fun x _ => hA.mul_mul_conjTranspose_same (recordProjector f x))

theorem trace_recordPinch {ι X : Type*} [Fintype ι] [DecidableEq X]
    (f : ι → X) (A : Matrix ι ι ℂ) : Matrix.trace (recordPinch f A) = Matrix.trace A := by
  simp [Matrix.trace, recordPinch]

/-- Concrete amplification of computational dephasing by an arbitrary ancilla.
    Entries retain the ancilla block exactly when system indices agree. -/
def amplifiedDephase {ι κ : Type*} [DecidableEq ι]
    (A : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  recordPinch Prod.fst A

/-- Entry formula explicitly identifies this map with dephasing tensor identity. -/
theorem amplifiedDephase_apply {ι κ : Type*} [DecidableEq ι]
    (A : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) (a b : κ) :
    amplifiedDephase A (i, a) (j, b) = if i = j then A (i, a) (j, b) else 0 := rfl

/-- Complete positivity in finite dimensions, represented by every ancilla type. -/
theorem amplifiedDephase_posSemidef {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq ι] (A : Matrix (ι × κ) (ι × κ) ℂ)
    (hA : A.PosSemidef) : (amplifiedDephase A).PosSemidef :=
  recordPinch_posSemidef Prod.fst A hA

theorem recordPinch_add {ι X : Type*} [DecidableEq X] (f : ι → X)
    (A B : Matrix ι ι ℂ) : recordPinch f (A + B) = recordPinch f A + recordPinch f B := by
  ext i j
  by_cases h : f i = f j <;> simp [recordPinch, h]

theorem recordPinch_smul {ι X : Type*} [DecidableEq X] (f : ι → X)
    (c : ℂ) (A : Matrix ι ι ℂ) : recordPinch f (c • A) = c • recordPinch f A := by
  ext i j
  by_cases h : f i = f j <;> simp [recordPinch, h]

theorem recordPinch_idem {ι X : Type*} [DecidableEq X] (f : ι → X)
    (A : Matrix ι ι ℂ) : recordPinch f (recordPinch f A) = recordPinch f A := by
  ext i j
  by_cases h : f i = f j <;> simp [recordPinch, h]

/-- Pinching one register has block diagonal fixed points, rather than requiring
    the entire composite state to be diagonal. -/
theorem recordPinch_fixed_iff {ι X : Type*} [DecidableEq X] (f : ι → X)
    (A : Matrix ι ι ℂ) :
    recordPinch f A = A ↔ ∀ i j, f i ≠ f j → A i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrFun (congrFun h i) j
    simpa [recordPinch, hij] using he.symm
  · intro h
    ext i j
    by_cases hij : f i = f j
    · simp [recordPinch, hij]
    · simp [recordPinch, hij, h i j hij]

end Sbtq
