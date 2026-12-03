import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

open Matrix
open scoped ComplexOrder

namespace MetaSBTLean

section TraceBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/--
For PSD `K`, prove a bound of the shape
`(eigenvalue i) ≤ trace K`, then derive `λ_max ≤ trace K`.
`maxEigenvalue` is not exposed under this exact name in the imported APIs, so we formulate the
pointwise eigenvalue bound. This declaration does not itself define a maximum.
-/
lemma eigenvalue_le_trace_of_posSemidef
    (K : Matrix n n ℝ) (hK : K.PosSemidef) (i : n) :
    hK.isHermitian.eigenvalues i ≤ K.trace := by
  have hnonneg : ∀ j : n, 0 ≤ hK.isHermitian.eigenvalues j := hK.eigenvalues_nonneg
  have hle_sum :
      hK.isHermitian.eigenvalues i ≤
        Finset.sum (Finset.univ : Finset n) (fun j => hK.isHermitian.eigenvalues j) := by
    classical
    simpa using
      (Finset.single_le_sum
        (s := (Finset.univ : Finset n))
        (f := fun j => hK.isHermitian.eigenvalues j)
        (by
          intro j hj
          exact hnonneg j)
        (by simp : i ∈ (Finset.univ : Finset n)))
  have htrace :
      K.trace = Finset.sum (Finset.univ : Finset n) (fun j => hK.isHermitian.eigenvalues j) := by
    simpa using hK.isHermitian.trace_eq_sum_eigenvalues
  calc
    hK.isHermitian.eigenvalues i ≤
        Finset.sum (Finset.univ : Finset n) (fun j => hK.isHermitian.eigenvalues j) := hle_sum
    _ = K.trace := htrace.symm

/--
Pointwise maximum-eigenvalue-to-trace wrapper for PSD matrices.
For finite `n`, this provides the `∀ i` form of `λ_max ≤ trace`.
-/
lemma max_eig_le_trace
    (K : Matrix n n ℝ) (hK : K.PosSemidef) :
    ∀ i : n, hK.isHermitian.eigenvalues i ≤ K.trace := by
  intro i
  exact eigenvalue_le_trace_of_posSemidef K hK i

/--
Instantiate the PSD bound at rectangular real Gram matrices.
-/
lemma eigenvalue_conjTranspose_mul_self_le_trace
    {b : Type*} [Fintype b] (A : Matrix b n ℝ) (i : n) :
    (isHermitian_conjTranspose_mul_self A).eigenvalues i ≤ (Aᴴ * A).trace := by
  exact eigenvalue_le_trace_of_posSemidef (Aᴴ * A)
    (Matrix.posSemidef_conjTranspose_mul_self A) i

/-- The complex/real PSD bound uses the real part of the trace. -/
lemma eigenvalue_le_re_trace_of_posSemidef
    {𝕜 : Type*} [RCLike 𝕜] (K : Matrix n n 𝕜) (hK : K.PosSemidef) (i : n) :
    hK.isHermitian.eigenvalues i ≤ RCLike.re K.trace := by
  classical
  have htrace : RCLike.re K.trace = ∑ j, hK.isHermitian.eigenvalues j := by
    rw [hK.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [htrace]
  exact Finset.single_le_sum (fun j _ => hK.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Rectangular complex/real cell Gram matrices satisfy the same spectral bound. -/
lemma eigenvalue_gram_le_re_trace
    {𝕜 b : Type*} [RCLike 𝕜] [Fintype b] (A : Matrix b n 𝕜) (i : n) :
    (isHermitian_conjTranspose_mul_self A).eigenvalues i ≤ RCLike.re (Aᴴ * A).trace := by
  exact eigenvalue_le_re_trace_of_posSemidef (Aᴴ * A)
    (Matrix.posSemidef_conjTranspose_mul_self A) i

omit [DecidableEq n] in
/-- The Gram trace is the sum of diagonal entries of the row-space Gram matrix. -/
lemma gram_trace_eq_sum_row_diagonal
    {𝕜 b : Type*} [RCLike 𝕜] [Fintype b]
    (A : Matrix b n 𝕜) :
    (Aᴴ * A).trace = ∑ x, (A * Aᴴ) x x := by
  rw [Matrix.trace_mul_comm]
  rfl

/-- A common trace envelope bounds every cell eigenvalue; no orthogonality is needed. -/
lemma cell_eigenvalue_le_trace_envelope
    {𝕜 b c : Type*} [RCLike 𝕜] [Fintype b]
    (A : c → Matrix b n 𝕜) (T : ℝ)
    (hT : ∀ cell, RCLike.re ((A cell)ᴴ * A cell).trace ≤ T) (cell : c) (i : n) :
    (isHermitian_conjTranspose_mul_self (A cell)).eigenvalues i ≤ T := by
  exact (eigenvalue_gram_le_re_trace (A cell) i).trans (hT cell)

omit [DecidableEq n] in
/-- A proved lemma in the `AᴴA` direction available now in mathlib. -/
lemma trace_conjTranspose_mul_self_nonneg
    {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R] [StarOrderedRing R]
    {b : Type*} [Fintype b] (A : Matrix b n R) :
    0 ≤ (Aᴴ * A).trace := by
  simpa using (Matrix.PosSemidef.trace_nonneg
    (A := Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A))

end TraceBounds

end MetaSBTLean
