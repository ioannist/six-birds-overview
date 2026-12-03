import SixBirds.ExtendedEntropy

open Matrix Finset

namespace SixBirds

noncomputable section

def pushforwardLaw {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (μ : ι → ℝ) (y : κ) : ℝ :=
  ∑ x, if f x = y then μ x else 0

theorem probability_pushforwardLaw {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (μ : ι → ℝ) (hμ : probability μ) : probability (pushforwardLaw f μ) := by
  constructor
  · intro y
    apply sum_nonneg
    intro x _
    split
    · exact hμ.1 x
    · exact le_refl 0
  · simp only [pushforwardLaw]
    rw [sum_comm]
    simpa using hμ.2

def pathMap {ι κ : Type} (f : ι → κ) {T : ℕ}
    (path : Fin (T + 1) → ι) : Fin (T + 1) → κ := fun t => f (path t)

lemma pathMap_reversePath {ι κ : Type} (f : ι → κ) {T : ℕ}
    (path : Fin (T + 1) → ι) : pathMap f (reversePath path) = reversePath (pathMap f path) := rfl

lemma reversePath_eq_iff {ι : Type} {T : ℕ} (p q : Fin (T + 1) → ι) :
    reversePath p = reversePath q ↔ p = q := by
  constructor
  · intro h; simpa using congrArg reversePath h
  · exact congrArg reversePath

def observedPathLaw {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (f : ι → κ) (T : ℕ) : (Fin (T + 1) → κ) → ℝ :=
  pushforwardLaw (pathMap f) (pathLaw μ P T)

/-- Coordinatewise observation commutes with reversal; no Markov assumption
    on the observed process is made. -/
theorem observedPathLaw_reversible {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hdb : detailedBalance μ P)
    (f : ι → κ) (T : ℕ) (path : Fin (T + 1) → κ) :
    observedPathLaw μ P f T (reversePath path) = observedPathLaw μ P f T path := by
  have hr (p : Fin (T + 1) → ι) : pathLaw μ P T (reversePath p) = pathLaw μ P T p := by
    rw [← backwardLaw_eq_reversed_pathLaw]
    exact (pathWeight_reversal_of_detailedBalance μ P hdb _ _).symm
  let e : Equiv.Perm (Fin (T + 1) → ι) :=
    ⟨reversePath, reversePath, reversePath_involutive, reversePath_involutive⟩
  unfold observedPathLaw pushforwardLaw
  calc
    (∑ p, if pathMap f p = reversePath path then pathLaw μ P T p else 0) =
        ∑ p, if pathMap f (reversePath p) = reversePath path then
          pathLaw μ P T (reversePath p) else 0 := by
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = ∑ p, if pathMap f p = path then pathLaw μ P T p else 0 := by
      simp only [pathMap_reversePath, reversePath_eq_iff, hr]

/-- Complete null audit after any coordinatewise observation, including the
    actual probability and reversal bridges. -/
theorem observed_path_null_audit {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (hμ : probability μ) (hP : stochastic P)
    (hdb : detailedBalance μ P) (f : ι → κ) (T : ℕ) :
    probability (observedPathLaw μ P f T) ∧
    (∀ path, observedPathLaw μ P f T (reversePath path) = observedPathLaw μ P f T path) ∧
    extendedKL (observedPathLaw μ P f T)
      (fun path => observedPathLaw μ P f T (reversePath path)) = 0 := by
  have hprob := probability_pushforwardLaw (pathMap f) _ (probability_pathLaw μ P hμ hP T)
  have hr := observedPathLaw_reversible μ P hdb f T
  refine ⟨hprob, hr, ?_⟩
  have hs : dominatedSupport (observedPathLaw μ P f T)
      (fun path => observedPathLaw μ P f T (reversePath path)) := by
    intro path hn
    change observedPathLaw μ P f T (reversePath path) ≠ 0
    rw [hr path]
    exact hn
  rw [extendedKL, if_pos hs]
  simp only [hr, edgeEntropy_self, sum_const_zero, ENNReal.ofReal_zero]

end
end SixBirds
