import SixBirdsNeedles.MainCore.DefectBudget
import Mathlib.Analysis.InnerProductSpace.Completion

/-! General positive operators admit Hilbert-space Gram factors. The construction
completes the actual positive energy seminorm, including its null directions;
no inverse, lower coercivity bound, or closed range is required. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.MainCore
universe u
/-- A separate algebraic copy, before imposing the energy seminorm. -/
def PositiveEnergyCopy (Y : Type u) := Y

instance PositiveEnergyCopy.instAddCommGroup (Y : Type u) [AddCommGroup Y] :
    AddCommGroup (PositiveEnergyCopy Y) := inferInstanceAs (AddCommGroup Y)

instance PositiveEnergyCopy.instModule (Y : Type u) [AddCommGroup Y] [Module ℝ Y] :
    Module ℝ (PositiveEnergyCopy Y) := inferInstanceAs (Module ℝ Y)

variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- To prove a property of every positive operator it suffices to prove it for
Hilbert-space Gram operators. The energy completion constructs the factor. -/
theorem positive_gram_induction (P : (Y →L[ℝ] Y) → Prop)
    (hgram : ∀ (Z : Type u) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
      (J : Y →L[ℝ] Z), P (J† ∘L J))
    (A : Y →L[ℝ] Y) (hA : A.IsPositive) : P A := by
  let core : PreInnerProductSpace.Core ℝ (PositiveEnergyCopy Y) := {
    inner := fun x y => inner ℝ (E := Y) x (A y)
    conj_inner_symm := by
      intro x y
      change inner ℝ (E := Y) y (A x) = inner ℝ (E := Y) x (A y)
      rw [real_inner_comm]
      exact hA.inner_left_eq_inner_right (x : Y) (y : Y)
    re_inner_nonneg := fun x => hA.re_inner_nonneg_right (x : Y)
    add_left := by
      intro x y z
      exact inner_add_left (E := Y) x y (A z)
    smul_left := by
      intro x y r
      exact inner_smul_left (E := Y) x (A y) r }
  letI : PreInnerProductSpace.Core ℝ (PositiveEnergyCopy Y) := core
  letI : SeminormedAddCommGroup (PositiveEnergyCopy Y) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (PositiveEnergyCopy Y) _ _ _ core
  letI : InnerProductSpace ℝ (PositiveEnergyCopy Y) := InnerProductSpace.ofCore core
  let Z := UniformSpace.Completion (PositiveEnergyCopy Y)
  let J₀ : Y →ₗ[ℝ] Z := {
    toFun := fun x => UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y) x
    map_add' := by
      intro x y
      exact map_add (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y)) x y
    map_smul' := by
      intro r x
      exact map_smul (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y)) r x }
  have hbound (x : Y) : ‖J₀ x‖ ≤ (‖A‖ + 1) * ‖x‖ := by
    change ‖UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := PositiveEnergyCopy Y) x‖ ≤ _
    simp only [UniformSpace.Completion.coe_toComplL]
    rw [UniformSpace.Completion.norm_coe]
    change Real.sqrt ⟪x, A x⟫_ℝ ≤ _
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have ha : ‖A‖ ≤ (‖A‖ + 1) ^ 2 := by nlinarith [norm_nonneg A, sq_nonneg ‖A‖]
    calc
      ⟪x, A x⟫_ℝ ≤ ‖x‖ * ‖A x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (‖A‖ + 1) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = ((‖A‖ + 1) * ‖x‖) ^ 2 := by ring
  let J := J₀.mkContinuous (‖A‖ + 1) hbound
  have he : J† ∘L J = A := by
    ext y
    apply ext_inner_left ℝ
    intro x
    change ⟪x, (J†) (J y)⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact UniformSpace.Completion.inner_coe (𝕜 := ℝ) (E := PositiveEnergyCopy Y) x y
  rw [← he]
  exact hgram Z J

end SixBirdsNeedles.MainCore
