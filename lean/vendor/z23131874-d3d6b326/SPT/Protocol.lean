import SPT.FiniteKernel
import Mathlib.Tactic.Ring

namespace SPT

universe u v
variable {X : Type u} {Φ : Type v}

/-- Detailed balance is explicitly relative to a declared initial measure. -/
def DetailedBalance {Z : Type*} (ρ : Z → ℝ) (P : Z → Z → ℝ) : Prop :=
  ∀ i j, ρ i * P i j = ρ j * P j i

/-- The asynchronous phase/state mixture used in the experiment. This is not
    the deterministic periodic schedule kernel. -/
def asynchronousProtocol [DecidableEq X] [DecidableEq Φ]
    (K : Φ → X → X → ℝ) (S : Φ → Φ → ℝ) (a : ℝ) :
    (Φ × X) → (Φ × X) → ℝ := fun z z' =>
  a * (if z'.2 = z.2 then 1 else 0) * S z.1 z'.1 +
  (1 - a) * (if z'.1 = z.1 then 1 else 0) * K z.1 z.2 z'.2

/-- Common micro detailed balance and phase detailed balance imply joint
    detailed balance. Stochasticity and 0≤a≤1 are separately needed for this
    algebraic function to be a probability kernel. -/
theorem asynchronousProtocol_detailedBalance [DecidableEq X] [DecidableEq Φ]
    (K : Φ → X → X → ℝ) (S : Φ → Φ → ℝ) (a : ℝ)
    (π : X → ℝ) (s : Φ → ℝ)
    (hK : ∀ φ, DetailedBalance π (K φ)) (hS : DetailedBalance s S) :
    DetailedBalance (fun z : Φ × X => s z.1 * π z.2)
      (asynchronousProtocol K S a) := by
  rintro ⟨φ, x⟩ ⟨ψ, y⟩
  change s φ * π x *
      (a * (if y = x then 1 else 0) * S φ ψ +
       (1 - a) * (if ψ = φ then 1 else 0) * K φ x y) =
    s ψ * π y *
      (a * (if x = y then 1 else 0) * S ψ φ +
       (1 - a) * (if φ = ψ then 1 else 0) * K ψ y x)
  by_cases hx : x = y
  · subst y
    by_cases hφ : φ = ψ
    · subst ψ
      rfl
    · simp only [hφ, Ne.symm hφ, if_false, if_true, mul_zero, zero_mul, add_zero,
        mul_one]
      calc
        s φ * π x * (a * S φ ψ) = π x * a * (s φ * S φ ψ) := by ring
        _ = π x * a * (s ψ * S ψ φ) := by rw [hS φ ψ]
        _ = s ψ * π x * (a * S ψ φ) := by ring
  · by_cases hφ : φ = ψ
    · subst ψ
      simp only [hx, Ne.symm hx, if_false, if_true, mul_zero, zero_mul, zero_add,
        mul_one]
      calc
        s φ * π x * ((1 - a) * K φ x y) = s φ * (1 - a) * (π x * K φ x y) := by ring
        _ = s φ * (1 - a) * (π y * K φ y x) := by rw [hK φ x y]
        _ = s φ * π y * ((1 - a) * K φ y x) := by ring
    · simp [hx, Ne.symm hx, hφ, Ne.symm hφ]

/-- Detailed balance plus stochastic rows gives stationarity of the declared
    weights; their normalization is a separate probability assumption. -/
theorem detailedBalance_stationary {Z : Type*} [Fintype Z]
    {ρ : Z → ℝ} {P : Matrix Z Z ℝ}
    (hP : Stochastic P) (hDB : DetailedBalance ρ P) (j : Z) :
    (∑ i, ρ i * P i j) = ρ j := by
  calc
    (∑ i, ρ i * P i j) = ∑ i, ρ j * P j i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hDB i j
    _ = ρ j := by rw [← Finset.mul_sum, hP.2 j, mul_one]

end SPT
