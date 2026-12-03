import SixBirdsSAU.Domain.SquareZeroMinimality
import SixBirdsSAU.Domain.JetCertificate
import SixBirdsSAU.Domain.SmoothGerms
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

noncomputable section

namespace SixBirdsSAU.Domain.PolynomialJets.RealDefinitions

open Polynomial TrivSqZeroExt Framework
open scoped ContDiff

/-- The source polynomial quotient itself. -/
abbrev DualQuotient := AdjoinRoot (Polynomial.X ^ 2 : ℝ[X])

def quotientEquiv : DualQuotient ≃ₐ[ℝ] DualNumber ℝ :=
  dualNumberQuotientEquiv

def epsilon : DualQuotient := AdjoinRoot.root (Polynomial.X ^ 2)

@[simp] theorem quotientEquiv_epsilon : quotientEquiv epsilon = DualNumber.eps := by
  simp [quotientEquiv, epsilon, dualNumberQuotientEquiv, quotientToDual]

theorem epsilon_square_zero : epsilon ^ 2 = 0 := by
  simpa only [epsilon, pow_two] using (quotient_root_square_zero (k := ℝ))

theorem epsilon_ne_zero : epsilon ≠ 0 := by
  intro zero
  have same := congrArg quotientEquiv zero
  simp at same
  exact PolynomialJets.epsilon_ne_zero same

def standardPart : DualQuotient →ₐ[ℝ] ℝ :=
  (TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp quotientEquiv.toAlgHom

def coefficient : DualQuotient →ₗ[ℝ] ℝ :=
  (TrivSqZeroExt.sndHom ℝ ℝ).comp quotientEquiv.toLinearMap

def quotientFirstJet (x : ℝ) : ℝ[X] →ₐ[ℝ] DualQuotient :=
  aeval (algebraMap ℝ DualQuotient x + epsilon)

/-- All operations in the dual-number source definition have their actual quotient types. -/
structure DualAlgebraData where
  standardPart : DualQuotient →ₐ[ℝ] ℝ
  coefficient : DualQuotient →ₗ[ℝ] ℝ
  firstJet : ℝ → (ℝ[X] →ₐ[ℝ] DualQuotient)

def dualNumberAlgebra : DualAlgebraData :=
  ⟨standardPart, coefficient, quotientFirstJet⟩

def normalForm (a b : ℝ) : DualQuotient :=
  algebraMap ℝ DualQuotient a + algebraMap ℝ DualQuotient b * epsilon

@[simp] theorem normalForm_image (a b : ℝ) :
    quotientEquiv (normalForm a b) = (⟨a, b⟩ : DualNumber ℝ) := by
  rw [normalForm, map_add, map_mul, quotientEquiv.commutes,
    quotientEquiv.commutes, quotientEquiv_epsilon]
  ext <;> simp [algebraMap_eq_inl]

theorem unique_normal_form (z : DualQuotient) :
    ∃! ab : ℝ × ℝ, z = normalForm ab.1 ab.2 := by
  refine ⟨⟨(quotientEquiv z).fst, (quotientEquiv z).snd⟩, ?_, ?_⟩
  · apply quotientEquiv.injective
    rw [normalForm_image]
    rfl
  · intro ab representation
    have coordinates := congrArg quotientEquiv representation
    rw [normalForm_image] at coordinates
    apply Prod.ext
    · exact (congrArg TrivSqZeroExt.fst coordinates).symm
    · exact (congrArg TrivSqZeroExt.snd coordinates).symm

@[simp] theorem standardPart_normalForm (a b : ℝ) :
    dualNumberAlgebra.standardPart (normalForm a b) = a := by
  change (quotientEquiv (normalForm a b)).fst = a
  simp

@[simp] theorem coefficient_normalForm (a b : ℝ) :
    dualNumberAlgebra.coefficient (normalForm a b) = b := by
  change (quotientEquiv (normalForm a b)).snd = b
  simp

theorem quotientFirstJet_image (x : ℝ) (p : ℝ[X]) :
    quotientEquiv (quotientFirstJet x p) = jet x p := by
  rw [quotientFirstJet, ← aeval_algHom_apply]
  congr 1
  rw [map_add, quotientEquiv.commutes, quotientEquiv_epsilon]
  rfl

@[simp] theorem quotient_first_jet_value (x : ℝ) (p : ℝ[X]) :
    dualNumberAlgebra.standardPart (dualNumberAlgebra.firstJet x p) = p.eval x := by
  change (quotientEquiv (quotientFirstJet x p)).fst = p.eval x
  rw [quotientFirstJet_image]
  exact standard_part_value p x

@[simp] theorem quotient_first_jet_derivative (x : ℝ) (p : ℝ[X]) :
    dualNumberAlgebra.coefficient (dualNumberAlgebra.firstJet x p) =
      deriv (fun t => p.eval t) x := by
  change (quotientEquiv (quotientFirstJet x p)).snd = _
  rw [quotientFirstJet_image]
  exact coefficient_real_derivative p x

/-- The coefficient audit is linear and satisfies the actual product rule. -/
theorem coefficient_product_rule (z w : DualQuotient) :
    dualNumberAlgebra.coefficient (z * w) =
      dualNumberAlgebra.standardPart z * dualNumberAlgebra.coefficient w +
        dualNumberAlgebra.coefficient z * dualNumberAlgebra.standardPart w := by
  change (quotientEquiv (z * w)).snd =
    (quotientEquiv z).fst * (quotientEquiv w).snd +
      (quotientEquiv z).snd * (quotientEquiv w).fst
  rw [map_mul, DualNumber.snd_mul]

/-- Treating the coefficient channel as a multiplicative audit fails on the actual direction. -/
theorem coefficient_not_multiplicative :
    dualNumberAlgebra.coefficient (epsilon * epsilon) ≠
      dualNumberAlgebra.coefficient epsilon * dualNumberAlgebra.coefficient epsilon := by
  change (quotientEquiv (epsilon * epsilon)).snd ≠
    (quotientEquiv epsilon).snd * (quotientEquiv epsilon).snd
  rw [map_mul, quotientEquiv_epsilon]
  simp

/-- Both interfaces have the actual polynomial input carrier. -/
def interfacePair (x : ℝ) :
    (ℝ[X] → ℝ) × (ℝ[X] →ₐ[ℝ] DualQuotient) :=
  (fun p => p.eval x, quotientFirstJet x)

def valueInterface (x : ℝ) : ℝ[X] → ℝ := fun p => p.eval x

def derivativeInterface (x : ℝ) : ℝ[X] → ℝ :=
  fun p => deriv (fun t => p.eval t) x

/-- The source defect is the exact zero-or-one function, without an algorithmic claim. -/
def valueOnlyDefect (x : ℝ) (m : ℝ → ℝ) : ℕ := by
  classical
  exact if m ∘ valueInterface x = derivativeInterface x then 0 else 1

/-- The candidate class is fixed by the defect domain, and the threshold is numerical. -/
structure ValueOnlyProblemData where
  defect : (ℝ → ℝ) → ℕ
  passThreshold : ℕ

def valueOnlyProblem (x : ℝ) : ValueOnlyProblemData :=
  ⟨valueOnlyDefect x, 0⟩

theorem value_only_pass_iff (x : ℝ) (m : ℝ → ℝ) :
    (valueOnlyProblem x).defect m = (valueOnlyProblem x).passThreshold ↔
      m ∘ valueInterface x = derivativeInterface x := by
  classical
  simp [valueOnlyProblem, valueOnlyDefect]

theorem value_only_defect_one (x : ℝ) (m : ℝ → ℝ) :
    (valueOnlyProblem x).defect m = 1 := by
  have cannot : m ∘ valueInterface x ≠ derivativeInterface x := by
    intro recovery
    apply derivative_not_value_factor x
    refine ⟨m, fun p => ?_⟩
    have atPolynomial := congrFun recovery p
    simpa only [Function.comp_apply, valueInterface, derivativeInterface, p.deriv] using atPolynomial
  simp [valueOnlyProblem, valueOnlyDefect, cannot]

/-- The certificate's logical lower test has precisely the source numerical meaning. -/
theorem value_only_test_matches_profile (x : ℝ) (m : ℝ → ℝ) :
    (valueOnlyProblem x).defect m = 0 ↔
      (jetProfile x).lowerEvaluation () ((jetProfile x).lowerDefect () m) := by
  rw [show (0 : ℕ) = (valueOnlyProblem x).passThreshold from rfl, value_only_pass_iff]
  change m ∘ valueInterface x = derivativeInterface x ↔
    ∀ p : ℝ[X], m (p.eval x) = p.derivative.eval x
  constructor
  · intro equal p
    have atPolynomial := congrFun equal p
    simpa only [Function.comp_apply, valueInterface, derivativeInterface, p.deriv] using atPolynomial
  · intro equal
    funext p
    simpa only [Function.comp_apply, valueInterface, derivativeInterface, p.deriv] using equal p

/-- Polynomial evaluation yields actual smooth neighbourhood germs. -/
def polynomialGerm (x : ℝ) : ℝ[X] →ₐ[ℝ] SmoothGerms.SmoothGerm x where
  toFun p := SmoothGerms.ofFun x (fun t => p.eval t)
    (SmoothGerms.LocallySmooth.of_global (by simpa using p.contDiff_aeval ∞))
  map_zero' := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun t => by simp)
  map_one' := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun t => by simp)
  map_add' p q := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun t => by simp)
  map_mul' p q := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun t => by simp)
  commutes' r := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun t => by simp)

/-- The polynomial and genuine smooth jets commute under the concrete quotient identification. -/
theorem polynomial_smooth_jet_compatibility (x : ℝ) (p : ℝ[X]) :
    SmoothGerms.jet x (polynomialGerm x p) =
      quotientEquiv (dualNumberAlgebra.firstJet x p) := by
  change (⟨p.eval x, deriv (fun t => p.eval t) x⟩ : DualNumber ℝ) =
    quotientEquiv (quotientFirstJet x p)
  rw [quotientFirstJet_image, first_jet_formula, p.deriv]

/-- The two actual ideal-square quotients have the same value/derivative readout on polynomials. -/
theorem polynomial_first_jet_quotient_compatibility (x : ℝ) (p : ℝ[X]) :
    SmoothGerms.firstJetEquiv x
      (Ideal.Quotient.mkₐ ℝ ((SmoothGerms.vanishingIdeal x) ^ 2) (polynomialGerm x p)) =
      quotientEquiv (dualNumberAlgebra.firstJet x p) := by
  rw [SmoothGerms.firstJetEquiv_mk]
  exact polynomial_smooth_jet_compatibility x p

end SixBirdsSAU.Domain.PolynomialJets.RealDefinitions

end
