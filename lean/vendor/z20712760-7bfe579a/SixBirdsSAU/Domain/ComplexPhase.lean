import SixBirdsSAU.Domain.ComplexCompletion
import SixBirdsSAU.Cases.ImaginaryCertificate
import Mathlib.Tactic.NormNum

/-! Relate the actual C4 skeleton to complex numbers and to every faithful
real-linear half-step. This is not a core-reduction theorem for arbitrary finite
root-composite carriers such as the C8 and five-state controls. -/

namespace SixBirdsSAU.Domain.ComplexPhase

open Cases.Imaginary

def phase : C4 → ℂ
  | .one => 1
  | .i => Complex.I
  | .negOne => -1
  | .negI => -Complex.I

def shadowScalar : Y3 → ℂ
  | .neg => -1
  | .zero => 0
  | .pos => 1

theorem phase_injective : Function.Injective phase := by
  intro a b same
  have real := congrArg Complex.re same
  have imaginary := congrArg Complex.im same
  cases a <;> cases b <;> try rfl
  all_goals norm_num [phase] at *

theorem phase_step (z : C4) : phase (quarterTurn z) = Complex.I * phase z := by
  cases z <;> simp [phase, quarterTurn]

theorem phase_shadow (z : C4) : (phase z).re = (shadowScalar (realShadow z)).re := by
  cases z <;> simp [phase, shadowScalar, realShadow]

theorem no_literalization :
    (¬ ∃ lower : Y3 → Y3, Cases.Descends realShadow quarterTurn lower) ∧
    (¬ ∃ y : Y3, shadowScalar y = phase C4.i) ∧
    (¬ ∃ r : ℝ, (r : ℂ) = Complex.I) := by
  refine ⟨lem_imag_G_nondescends, ?_, ?_⟩
  · rintro ⟨y, same⟩
    have imaginary := congrArg Complex.im same
    cases y <;> norm_num [shadowScalar, phase] at imaginary
  · rintro ⟨r, same⟩
    have imaginary := congrArg Complex.im same
    norm_num at imaginary

theorem composite_not_generator :
    (∃ lower : Y3 → Y3, Cases.Descends realShadow halfTurn lower) ∧
    ¬ ∃ lower : Y3 → Y3, Cases.Descends realShadow quarterTurn lower := by
  refine ⟨⟨lowerReversal, ?_⟩, lem_imag_G_nondescends⟩
  intro z
  cases z <;> rfl

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

noncomputable def operatorPhase (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (z : C4) : V →ₗ[ℝ] V := ComplexAlgebra.complexLift J square (phase z)

theorem operatorPhase_injective [Nontrivial V] (J : V →ₗ[ℝ] V)
    (square : J.comp J = -LinearMap.id) : Function.Injective (operatorPhase J square) := by
  intro a b same
  exact phase_injective (ComplexAlgebra.complexLift_injective J square same)

theorem operatorPhase_step (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id) (z : C4) :
    operatorPhase J square (quarterTurn z) = J * operatorPhase J square z := by
  simp [operatorPhase, phase_step, map_mul]

end SixBirdsSAU.Domain.ComplexPhase
