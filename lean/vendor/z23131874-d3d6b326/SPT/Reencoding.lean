import SPT.FiniteKernel
import SPT.PackagingEquiv

namespace SPT

universe u v w u' v' w'
variable {Z : Type u} {X : Type v} {Y : Type w}
variable {Z' : Type u'} {X' : Type v'} {Y' : Type w'}

/-- Bijective reindexing preserves the supplied operators. It does not construct
    missing source dynamics, prototypes, or audits from a finiteness assertion. -/
def transportMatrix (c : Z ≃ Z') (d : X ≃ X') (M : Matrix Z X ℝ) : Matrix Z' X' ℝ :=
  M.submatrix c.symm d.symm

theorem transportMatrix_mul [Fintype X] [Fintype X']
    (c : Z ≃ Z') (d : X ≃ X') (e : Y ≃ Y')
    (A : Matrix Z X ℝ) (B : Matrix X Y ℝ) :
    transportMatrix c d A * transportMatrix d e B = transportMatrix c e (A * B) :=
  Matrix.submatrix_mul_equiv A B c.symm d.symm e.symm

theorem transportMatrix_stochastic [Fintype X] [Fintype X']
    (c : Z ≃ Z') (d : X ≃ X') {M : Matrix Z X ℝ} (hM : Stochastic M) :
    Stochastic (transportMatrix c d M) := by
  constructor
  · intro i j
    exact hM.1 (c.symm i) (d.symm j)
  · intro i
    change (∑ j, M (c.symm i) (d.symm j)) = 1
    rw [d.symm.sum_comp]
    exact hM.2 _

theorem transportMatrix_one [Fintype Z] [Fintype Z'] [DecidableEq Z] [DecidableEq Z']
    (c : Z ≃ Z') : transportMatrix c c (1 : Matrix Z Z ℝ) = 1 := by
  ext i j
  simp [transportMatrix, Matrix.submatrix_apply, Matrix.one_apply]

theorem transportMatrix_pow [Fintype Z] [Fintype Z'] [DecidableEq Z] [DecidableEq Z']
    (c : Z ≃ Z') (P : Matrix Z Z ℝ) (τ : ℕ) :
    transportMatrix c c (P ^ τ) = (transportMatrix c c P) ^ τ := by
  induction τ with
  | zero => simpa using transportMatrix_one c
  | succ τ ih =>
    rw [pow_succ, pow_succ, ← transportMatrix_mul c c c, ih]

theorem transportMatrix_lens [DecidableEq X] [DecidableEq X']
    (c : Z ≃ Z') (d : X ≃ X') (f : Z → X) :
    transportMatrix c d (lensMatrix f) = lensMatrix (fun z => d (f (c.symm z))) := by
  ext z x
  simp [transportMatrix, Matrix.submatrix_apply, lensMatrix,
    Equiv.apply_eq_iff_eq_symm_apply]

/-- The whole declared empirical constructor commutes with reencoding,
    including the actual prototypes, with no idempotence assumption. -/
theorem transport_empirical [Fintype Z] [Fintype Z'] [Fintype X] [Fintype X']
    [DecidableEq Z] [DecidableEq Z'] [DecidableEq X] [DecidableEq X']
    (c : Z ≃ Z') (d : X ≃ X') (P : Matrix Z Z ℝ) (f : Z → X)
    (U : Matrix X Z ℝ) (τ : ℕ) :
    transportMatrix c c (P ^ τ * lensMatrix f * U) =
      (transportMatrix c c P) ^ τ *
      lensMatrix (fun z => d (f (c.symm z))) * transportMatrix d c U := by
  rw [← transportMatrix_mul c d c, ← transportMatrix_mul c c d,
    transportMatrix_pow, transportMatrix_lens]

end SPT
