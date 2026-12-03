import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import SixBirdsSAU.Framework

/-!
Polynomial jets are actual polynomial evaluations in the square-zero algebra.
The coordinate formula is derived, including scaled directions used in the
chain rule. Real derivatives are linked to the formal polynomial derivative.
-/

namespace SixBirdsSAU.Domain.PolynomialJets

open Polynomial TrivSqZeroExt

variable {R : Type u} [CommRing R]

def point (x d : R) : DualNumber R := inl x + inr d

@[simp] theorem point_fst (x d : R) : (point x d).fst = x := by simp [point]
@[simp] theorem point_snd (x d : R) : (point x d).snd = d := by simp [point]

@[simp] theorem point_eq_pair (x d : R) :
    point x d = (⟨x, d⟩ : DualNumber R) := by ext <;> simp [point]

theorem dual_eval (p : R[X]) (x d : R) :
    aeval (point x d) p =
      (⟨p.eval x, p.derivative.eval x * d⟩ : DualNumber R) := by
  induction p using Polynomial.induction_on with
  | C a =>
    ext <;> simp [algebraMap_eq_inl]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [derivative_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc] at ⊢
    rw [map_mul, ih]
    ext <;> simp [derivative_mul, eval_mul, eval_add]
    ring

def jet (x : R) : R[X] →ₐ[R] DualNumber R :=
  aeval (point x 1)

theorem first_jet_formula (p : R[X]) (x : R) :
    jet x p = (⟨p.eval x, p.derivative.eval x⟩ : DualNumber R) := by
  have formula := dual_eval p x 1
  simpa only [jet, mul_one] using formula

theorem standard_part_value (p : R[X]) (x : R) :
    (jet x p).fst = p.eval x := by
  have formula := first_jet_formula p x
  exact congrArg TrivSqZeroExt.fst formula

theorem coefficient_derivative (p : R[X]) (x : R) :
    (jet x p).snd = p.derivative.eval x := by
  have formula := first_jet_formula p x
  exact congrArg TrivSqZeroExt.snd formula

theorem product_rule (p q : R[X]) (x : R) :
    (jet x (p * q)).snd = p.derivative.eval x * q.eval x + p.eval x * q.derivative.eval x := by
  rw [map_mul, DualNumber.snd_mul, standard_part_value, coefficient_derivative,
    coefficient_derivative, standard_part_value]
  exact add_comm _ _

theorem chain_rule (p q : R[X]) (x : R) :
    (aeval (jet x q) p).snd = p.derivative.eval (q.eval x) * q.derivative.eval x := by
  have formula := dual_eval p (q.eval x) (q.derivative.eval x)
  rw [first_jet_formula, ← point_eq_pair]
  exact congrArg TrivSqZeroExt.snd formula

theorem derivative_comp_rule (p q : R[X]) (x : R) :
    (p.comp q).derivative.eval x = p.derivative.eval (q.eval x) * q.derivative.eval x := by
  simp [derivative_comp, eval_comp, mul_comm]

variable [Nontrivial R]

theorem epsilon_ne_zero : (DualNumber.eps : DualNumber R) ≠ 0 := by
  intro zero
  have h := congrArg TrivSqZeroExt.snd zero
  simp at h

theorem epsilon_not_scalar : (DualNumber.eps : DualNumber R) ∉
    Set.range (algebraMap R (DualNumber R)) := by
  rintro ⟨a, same⟩
  have h := congrArg TrivSqZeroExt.snd same
  simp [algebraMap_eq_inl] at h

theorem epsilon_strict : Framework.Strict
    (TrivSqZeroExt.fst : DualNumber R → R) (id : DualNumber R → DualNumber R) := by
  exact ⟨0, DualNumber.eps, rfl, (epsilon_ne_zero (R := R)).symm⟩

theorem derivative_not_value_factor (x : R) :
    ¬ ∃ m : R → R, ∀ p : R[X], m (p.eval x) = p.derivative.eval x := by
  rintro ⟨m, recovery⟩
  have zero := recovery 0
  have linear := recovery (X - C x)
  simp only [eval_zero, derivative_zero] at zero
  simp only [eval_sub, eval_X, eval_C, sub_self, derivative_sub, derivative_X,
    derivative_C, sub_zero, eval_one] at linear
  exact zero_ne_one (zero.symm.trans linear)

theorem value_only_saturated (x : R) :
    Framework.Sat (fun m : R → R => ∀ p : R[X], m (p.eval x) = p.derivative.eval x) := by
  intro m recovery
  exact derivative_not_value_factor x ⟨m, recovery⟩

theorem jet_strict (x : R) : Framework.Strict (fun p : R[X] => p.eval x) (jet x) := by
  refine ⟨0, X - C x, ?_, ?_⟩
  · simp
  · intro same
    have h := congrArg TrivSqZeroExt.snd same
    simp [coefficient_derivative] at h

theorem epsilon_nondescending :
    (DualNumber.eps : DualNumber R) ∉ Set.range (algebraMap R (DualNumber R)) ∧
    (0 : DualNumber R).fst = (DualNumber.eps : DualNumber R).fst ∧
    (0 : DualNumber R) ≠ DualNumber.eps ∧
    Framework.Strict (TrivSqZeroExt.fst : DualNumber R → R) id := by
  exact ⟨epsilon_not_scalar, rfl, epsilon_ne_zero.symm, epsilon_strict⟩

omit [Nontrivial R] in
theorem higher_terms_vanish (n : ℕ) (higher : 2 ≤ n) :
    (DualNumber.eps : DualNumber R) ^ n = 0 := by
  apply pow_eq_zero_of_le higher
  simpa only [pow_two] using (DualNumber.eps_mul_eps (R := R))

omit [Nontrivial R] in
theorem rules_descend (x : R) :
    (∀ p q : R[X], (jet x (p * q)).snd =
      p.derivative.eval x * q.eval x + p.eval x * q.derivative.eval x) ∧
    (∀ p q : R[X], (aeval (jet x q) p).snd =
      p.derivative.eval (q.eval x) * q.derivative.eval x) ∧
    (∀ n : ℕ, 2 ≤ n → (DualNumber.eps : DualNumber R) ^ n = 0) := by
  exact ⟨fun p q => product_rule p q x, fun p q => chain_rule p q x, higher_terms_vanish⟩

/-- Formal polynomial differentiation agrees with the ordinary real derivative. -/
theorem coefficient_real_derivative (p : ℝ[X]) (x : ℝ) :
    (jet x p).snd = deriv (fun t : ℝ => p.eval t) x := by
  rw [coefficient_derivative, p.deriv]

theorem no_real_nilpotent (r : ℝ) (squareZero : r ^ 2 = 0) : r = 0 := by
  exact eq_zero_of_pow_eq_zero squareZero

theorem real_nilpotent_obstruction :
    (∀ r : ℝ, r ^ 2 = 0 → r = 0) ∧
    (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 ∧
    (DualNumber.eps : DualNumber ℝ) ≠ 0 ∧
    (DualNumber.eps : DualNumber ℝ) ∉ Set.range (algebraMap ℝ (DualNumber ℝ)) := by
  exact ⟨no_real_nilpotent, higher_terms_vanish 2 (by omega), epsilon_ne_zero,
    epsilon_not_scalar⟩

end SixBirdsSAU.Domain.PolynomialJets
