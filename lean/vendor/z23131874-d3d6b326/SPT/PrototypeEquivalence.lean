import SPT.CompilationBoundary

namespace SPT

universe u v w t
variable {A : Type u} {X : Type v} {Z : Type w} {Y : Type t}

/-- A right-invertible reinjection cannot change equality of any input row
    arrays, including actual probability laws. -/
theorem right_inverse_lift_eq_iff [Fintype X] [Fintype Z] [DecidableEq X]
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (hsec : U * Q = 1)
    (M N : Matrix A X ℝ) : M * U = N * U ↔ M = N := by
  constructor
  · intro he
    have h := congrArg (fun L : Matrix A Z ℝ => L * Q) he
    simpa only [Matrix.mul_assoc,hsec,Matrix.mul_one] using h
  · intro he
    rw [he]

theorem right_inverse_lift_sameRow_iff [Fintype X] [Fintype Z] [DecidableEq X]
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (hsec : U * Q = 1)
    (M : Matrix A X ℝ) (a d : A) : SameRow (M * U) a d ↔ SameRow M a d := by
  constructor
  · intro h
    have hh := sameRow_mul Q h
    simpa only [Matrix.mul_assoc,hsec,Matrix.mul_one] using hh
  · intro h
    exact sameRow_mul U h

/-- For fixed evolution, lens and horizon, fiber-supported prototypes leave
    packaging equivalence on ALL law arrays unchanged. Stochasticity of the
    evolution or input arrays is not needed; probability laws are a special case. -/
theorem empirical_law_eq_iff_pre_lift [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (R : Matrix Z Z ℝ) (τ : ℕ) (f : Z → X) (U : Matrix X Z ℝ) (hU : Stochastic U)
    (hs : ∀ x z, f z ≠ x → U x z = 0) (p q : Matrix Y Z ℝ) :
    p * (R ^ τ * lensMatrix f * U) = q * (R ^ τ * lensMatrix f * U) ↔
      p * (R ^ τ * lensMatrix f) = q * (R ^ τ * lensMatrix f) := by
  simpa only [Matrix.mul_assoc] using
    right_inverse_lift_eq_iff (lensMatrix f) U (fiberLift_right_inverse f U hU hs)
      (p * (R ^ τ * lensMatrix f)) (q * (R ^ τ * lensMatrix f))

/-- Changing ONLY the final supported prototype lift changes representatives,
    but cannot change the empirical equivalence relation. Upstream prototype
    changes in a multi-stage route may change the pre-lift map and are not covered. -/
theorem supported_prototype_choice_equivalence_invariant
    [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (R : Matrix Z Z ℝ) (τ : ℕ) (f : Z → X)
    (U V : Matrix X Z ℝ) (hU : Stochastic U) (hV : Stochastic V)
    (hsU : ∀ x z, f z ≠ x → U x z = 0) (hsV : ∀ x z, f z ≠ x → V x z = 0)
    (p q : Matrix Y Z ℝ) :
    (p * (R ^ τ * lensMatrix f * U) = q * (R ^ τ * lensMatrix f * U)) ↔
      (p * (R ^ τ * lensMatrix f * V) = q * (R ^ τ * lensMatrix f * V)) :=
  (empirical_law_eq_iff_pre_lift R τ f U hU hsU p q).trans
    (empirical_law_eq_iff_pre_lift R τ f V hV hsV p q).symm

/-- The same invariant holds on point inputs, independently of whole-package
    idempotence. An equivalence relation's kernel and its fixed points differ. -/
theorem empirical_sameRow_iff_pre_lift [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (R : Matrix Z Z ℝ) (τ : ℕ) (f : Z → X) (U : Matrix X Z ℝ) (hU : Stochastic U)
    (hs : ∀ x z, f z ≠ x → U x z = 0) (a d : Z) :
    SameRow (R ^ τ * lensMatrix f * U) a d ↔ SameRow (R ^ τ * lensMatrix f) a d :=
  right_inverse_lift_sameRow_iff (lensMatrix f) U (fiberLift_right_inverse f U hU hs) _ a d

end SPT
