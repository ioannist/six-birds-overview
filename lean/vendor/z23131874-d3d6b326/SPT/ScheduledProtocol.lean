import SPT.FiniteKernel
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Fin.Basic

namespace SPT

open Matrix
universe u v
variable {X : Type u} {Φ : Type v}

/-- Autonomous realization of a supplied deterministic finite controller.
    The current phase selects the kernel BEFORE the controller advances. -/
def scheduledProtocol [DecidableEq Φ] (next : Φ → Φ)
    (K : Φ → Matrix X X ℝ) : Matrix (Φ × X) (Φ × X) ℝ :=
  fun z t => if next z.1 = t.1 then K z.1 z.2 t.2 else 0

/-- Chronological product along the actual controller orbit. -/
noncomputable def scheduledProduct [Fintype X] [DecidableEq X]
    (next : Φ → Φ) (K : Φ → Matrix X X ℝ) (φ : Φ) : ℕ → Matrix X X ℝ
  | 0 => 1
  | T + 1 => K φ * scheduledProduct next K (next φ) T

theorem scheduledProtocol_stochastic [Fintype X] [Fintype Φ] [DecidableEq Φ]
    (next : Φ → Φ) (K : Φ → Matrix X X ℝ) (hK : ∀ φ, Stochastic (K φ)) :
    Stochastic (scheduledProtocol next K) := by
  constructor
  · intro z t
    unfold scheduledProtocol
    split_ifs
    · exact (hK z.1).1 z.2 t.2
    · exact le_refl 0
  · rintro ⟨φ,x⟩
    simp only [Fintype.sum_prod_type,scheduledProtocol]
    simp [Finset.sum_ite_irrel, (hK φ).2 x]

theorem scheduledProduct_stochastic [Fintype X] [DecidableEq X]
    (next : Φ → Φ) (K : Φ → Matrix X X ℝ) (hK : ∀ φ, Stochastic (K φ))
    (φ : Φ) (T : ℕ) : Stochastic (scheduledProduct next K φ T) := by
  induction T generalizing φ with
  | zero => exact stochastic_one
  | succ T ih => exact stochastic_mul (hK φ) (ih (next φ))

/-- Every WHOLE autonomous power has the chronological source product in its
    unique actual phase block. No kernel positivity, periodicity or invertible
    controller premise is required for this algebraic identity. -/
theorem scheduledProtocol_power [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (next : Φ → Φ) (K : Φ → Matrix X X ℝ) (T : ℕ) (φ ψ : Φ) (x y : X) :
    (scheduledProtocol next K ^ T) (φ,x) (ψ,y) =
      if next^[T] φ = ψ then scheduledProduct next K φ T x y else 0 := by
  induction T generalizing φ x with
  | zero =>
    simp only [pow_zero,Function.iterate_zero,Function.id_def,scheduledProduct,Matrix.one_apply]
    by_cases hφ : φ = ψ <;> simp [hφ]
  | succ T ih =>
    rw [pow_succ',Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [scheduledProtocol,ite_mul,zero_mul]
    simp only [Finset.sum_ite_irrel]
    simp_rw [ih]
    rw [Function.iterate_succ_apply]
    by_cases hφ : next^[T] (next φ) = ψ
    · simp [hφ,scheduledProduct,Matrix.mul_apply]
    · simp [hφ]

/-- Literal cyclic controller on a positive number k+1 of phases. -/
def cyclicPhase (k : ℕ) : Fin (k + 1) → Fin (k + 1) := fun φ => φ + 1

open Fin.NatCast in
theorem cyclicPhase_iterate (k T : ℕ) (φ : Fin (k + 1)) :
    (cyclicPhase k)^[T] φ = φ + (↑T : Fin (k + 1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply',cyclicPhase,ih]
    simp [Nat.cast_add,add_assoc]

theorem cyclicPhase_full_period (k : ℕ) (φ : Fin (k + 1)) :
    (cyclicPhase k)^[k + 1] φ = φ := by
  rw [cyclicPhase_iterate]
  simp

/-- Actual periodic lift: apply K_phi, then advance phase modulo k+1. -/
def periodicProtocol (k : ℕ) (K : Fin (k + 1) → Matrix X X ℝ) :
    Matrix (Fin (k + 1) × X) (Fin (k + 1) × X) ℝ :=
  scheduledProtocol (cyclicPhase k) K

/-- The complete period is the ordered product K_phi K_next ...; every other
    target phase block is zero. This includes the one-phase boundary case. -/
theorem periodicProtocol_full_period [Fintype X] [DecidableEq X]
    (k : ℕ) (K : Fin (k + 1) → Matrix X X ℝ)
    (φ ψ : Fin (k + 1)) (x y : X) :
    (periodicProtocol k K ^ (k + 1)) (φ,x) (ψ,y) =
      if φ = ψ then scheduledProduct (cyclicPhase k) K φ (k + 1) x y else 0 := by
  rw [periodicProtocol,scheduledProtocol_power,cyclicPhase_full_period]

end SPT
