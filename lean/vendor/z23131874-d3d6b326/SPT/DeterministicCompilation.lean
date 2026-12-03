import SPT.PermutationCompilation
import SPT.CompilationBoundary

namespace SPT

universe u v
variable {α : Type u} {β : Type v}

theorem lensMatrix_injective [DecidableEq β] {f g : α → β}
    (h : lensMatrix f = lensMatrix g) : f = g := by
  funext x
  have hx := congrFun (congrFun h x) (f x)
  by_contra hne
  simp [lensMatrix, Ne.symm hne] at hx

theorem lensMatrix_mul_apply [Fintype α] [DecidableEq α]
    (d : α → α) (R : Matrix α β ℝ) (x : α) (y : β) :
    (lensMatrix d * R) x y = R (d x) y := by
  simp only [Matrix.mul_apply, lensMatrix, ite_mul, one_mul, zero_mul]
  simp

/-- Necessity holds even for arbitrary stochastic fiber-supported prototypes,
    not only for the delta prototypes returned by the compiler. -/
theorem empirical_exact_output_requires_descent_fixed_return
    {X : Type*} [Fintype α] [Fintype X] [DecidableEq α] [DecidableEq X]
    (d e : α → α) (f : α → X) (U : Matrix X α ℝ)
    (hU : Stochastic U) (hs : ∀ x z, f z ≠ x → U x z = 0)
    (houtput : lensMatrix d * lensMatrix f * U = lensMatrix e) :
    DescendsThrough d e ∧ FixedReturnCompatible d e := by
  let R := lensMatrix f * U
  have hR : R * R = R := by
    change (lensMatrix f * U) * (lensMatrix f * U) = lensMatrix f * U
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, fiberLift_right_inverse f U hU hs,
      Matrix.one_mul]
  have houtput' : lensMatrix d * R = lensMatrix e := by
    simpa only [R, Matrix.mul_assoc] using houtput
  have hrow (x : α) (z : α) : R (d x) z = lensMatrix e x z := by
    rw [← lensMatrix_mul_apply d R x z, houtput']
  have hfixed (x : α) (z : α) : R (e x) z = lensMatrix e x z := by
    calc
      R (e x) z = (lensMatrix e * R) x z := (lensMatrix_mul_apply e R x z).symm
      _ = ((lensMatrix d * R) * R) x z := by rw [houtput']
      _ = (lensMatrix d * (R * R)) x z := by rw [Matrix.mul_assoc]
      _ = (lensMatrix d * R) x z := by rw [hR]
      _ = lensMatrix e x z := by rw [houtput']
  constructor
  · intro x y hxy
    apply (sameRow_lensMatrix_iff e x y).mp
    intro z
    rw [← hrow x z, ← hrow y z, hxy]
  · intro x hx
    have hrows : SameRow (lensMatrix e) x (d x) := by
      intro z
      rw [← hrow x z, ← hfixed (d x) z, hx]
    exact ((sameRow_lensMatrix_iff e x (d x)).mp hrows).trans hx

/-- A supported delta-prototype representation, with the source fixed points as
    the actual labels. This is stronger than preserving equality classes. -/
def DeterministicMatrixPresentation [Fintype α] [DecidableEq α]
    (d e : α → α) : Prop :=
  ∃ f : α → Fix e, (∀ q, f (i q) = q) ∧
    lensMatrix d * lensMatrix f * lensMatrix (i (e := e)) = lensMatrix e

/-- The complete pointwise criterion returns a genuine empirical MATRIX
    operator, with actual finite fibers and source fixed-point prototypes. -/
theorem deterministicMatrixPresentation_iff [Fintype α] [DecidableEq α]
    {d e : α → α} (he : Idempotent e) :
    DeterministicMatrixPresentation d e ↔
      DescendsThrough d e ∧ FixedReturnCompatible d e := by
  constructor
  · rintro ⟨f, hf, hmatrix⟩
    rw [lensMatrix_comp, lensMatrix_comp] at hmatrix
    have hmaps := lensMatrix_injective hmatrix
    apply (exactPresentation_iff_descent_fixed_return he).mp
    refine ⟨f, i, hf, ?_⟩
    intro x
    exact congrFun hmaps x
  · rintro ⟨hd, hc⟩
    refine ⟨sourcePackageLens d e he, sourcePackageLens_section d e he hc, ?_⟩
    rw [lensMatrix_comp, lensMatrix_comp]
    congr 1
    funext x
    exact congrArg i (sourcePackageLens_after_dynamics d e he hd x)

/-- The returned delta prototypes are stochastic rather than mere formal rows. -/
theorem fixedPointLift_stochastic [Fintype α] [DecidableEq α] (e : α → α) :
    Stochastic (lensMatrix (i (e := e))) := lensMatrix_stochastic _

end SPT
