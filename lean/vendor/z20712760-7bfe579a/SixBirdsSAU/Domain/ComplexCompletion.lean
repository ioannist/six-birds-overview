import SixBirdsSAU.Domain.ComplexAlgebra
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace SixBirdsSAU.Domain.ComplexCompletion

open Module

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem square_apply (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id) (v : V) :
    J (J v) = -v := by
  have hv := congrArg (fun f : V →ₗ[ℝ] V => f v) square
  simpa using hv

theorem even_dimension [FiniteDimensional ℝ V] (J : V →ₗ[ℝ] V)
    (square : J.comp J = -LinearMap.id) : Even (Module.finrank ℝ V) := by
  have determinant := congrArg LinearMap.det square
  have det_neg_id : LinearMap.det (-LinearMap.id : V →ₗ[ℝ] V) =
      (-1 : ℝ) ^ Module.finrank ℝ V := by
    rw [show (-LinearMap.id : V →ₗ[ℝ] V) = (-1 : ℝ) • LinearMap.id by simp]
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  have relation : J.det * J.det = (-1 : ℝ) ^ Module.finrank ℝ V := by
    simpa only [LinearMap.det_comp, det_neg_id] using determinant
  rcases Nat.even_or_odd (Module.finrank ℝ V) with even | odd
  · exact even
  · have sign : (-1 : ℝ) ^ Module.finrank ℝ V = -1 := odd.neg_one_pow
    rw [sign] at relation
    nlinarith [sq_nonneg J.det]

/-- Every nonzero vector generates an independent real two-plane, even in an
infinite-dimensional carrier. The linear-map type supplies actual linearity.
-/
theorem independent_plane (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (e : V) (nonzero : e ≠ 0) : LinearIndependent ℝ ![e, J e] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro zero
    have contradiction := square_apply J square e
    rw [zero, J.map_zero] at contradiction
    exact nonzero (neg_eq_zero.mp contradiction.symm)
  · intro a relation
    have image := congrArg J relation
    simp only [J.map_smul, square_apply J square] at image
    have image' : J e = (-a) • e := by
      simpa only [smul_neg, neg_smul] using image.symm
    rw [image', smul_smul] at relation
    have coefficient : (a * (-a) - 1) • e = 0 := by
      rw [sub_smul, one_smul, relation, sub_self]
    have scalar := (smul_eq_zero.mp coefficient).resolve_right nonzero
    nlinarith [sq_nonneg a]

def realPlane (J : V →ₗ[ℝ] V) (e : V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range ![e, J e])

theorem realPlane_dimension (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (e : V) (nonzero : e ≠ 0) : Module.finrank ℝ (realPlane J e) = 2 := by
  simpa [realPlane] using finrank_span_eq_card (independent_plane J square e nonzero)

theorem realPlane_stable (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (e v : V) (inPlane : v ∈ realPlane J e) : J v ∈ realPlane J e := by
  have eMem : e ∈ realPlane J e := Submodule.subset_span
    (show e ∈ Set.range ![e, J e] from ⟨0, rfl⟩)
  have jMem : J e ∈ realPlane J e := Submodule.subset_span
    (show J e ∈ Set.range ![e, J e] from ⟨1, rfl⟩)
  apply Submodule.span_induction (p := fun v _ => J v ∈ realPlane J e) ?_ ?_ ?_ ?_ inPlane
  · rintro v ⟨i, rfl⟩
    fin_cases i
    · exact jMem
    · change J (J e) ∈ realPlane J e
      rw [square_apply J square]
      exact (realPlane J e).neg_mem eMem
  · simpa only [J.map_zero] using (realPlane J e).zero_mem
  · intro x y _ _ hx hy
    rw [J.map_add]
    exact (realPlane J e).add_mem hx hy
  · intro a x _ hx
    rw [J.map_smul]
    exact (realPlane J e).smul_mem a hx

theorem finite_dimension_lower_bound [FiniteDimensional ℝ V] [Nontrivial V]
    (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id) : 2 ≤ Module.finrank ℝ V := by
  obtain ⟨e, nonzero⟩ := exists_ne (0 : V)
  have lower := (independent_plane J square e nonzero).fintype_card_le_finrank
  simpa using lower

theorem cardinal_dimension_lower_bound [Nontrivial V] (J : V →ₗ[ℝ] V)
    (square : J.comp J = -LinearMap.id) : 2 ≤ Module.rank ℝ V := by
  obtain ⟨e, nonzero⟩ := exists_ne (0 : V)
  simpa using (independent_plane J square e nonzero).cardinal_lift_le_rank

noncomputable def planeBasis (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (dimension : Module.finrank ℝ V = 2) (e : V) (nonzero : e ≠ 0) : Basis (Fin 2) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank (independent_plane J square e nonzero)
    (by simpa using dimension.symm)

@[simp] theorem planeBasis_zero (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (dimension : Module.finrank ℝ V = 2) (e : V) (nonzero : e ≠ 0) :
    planeBasis J square dimension e nonzero 0 = e := by
  simp [planeBasis]

@[simp] theorem planeBasis_one (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (dimension : Module.finrank ℝ V = 2) (e : V) (nonzero : e ≠ 0) :
    planeBasis J square dimension e nonzero 1 = J e := by
  simp [planeBasis]

theorem two_dimensional_normal_form (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (dimension : Module.finrank ℝ V = 2) (e : V) (nonzero : e ≠ 0) :
    ∃ basis : Basis (Fin 2) ℝ V, basis 0 = e ∧ basis 1 = J e ∧
      LinearMap.toMatrix basis basis J = !![0, -1; 1, 0] := by
  let basis := planeBasis J square dimension e nonzero
  have first : basis 0 = e := planeBasis_zero J square dimension e nonzero
  have second : basis 1 = J e := planeBasis_one J square dimension e nonzero
  refine ⟨basis, first, second, ?_⟩
  have column₀ : J (basis 0) = basis 1 := by rw [first, second]
  have column₁ : J (basis 1) = -basis 0 := by rw [second, first, square_apply J square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, column₀, column₁]

/-- The actual complex scalar action induced by J, rather than a supplied
complex-structure witness. -/
noncomputable def complexModule (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id) :
    Module ℂ V :=
  Module.compHom V (ComplexAlgebra.complexLift J square).toRingHom

theorem complexModule_smul (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id)
    (z : ℂ) (v : V) :
    letI : Module ℂ V := complexModule J square
    z • v = z.re • v + z.im • J v := by
  change (ComplexAlgebra.complexLift J square z) v = _
  simp only [ComplexAlgebra.complexLift_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply]

theorem dimension_doubling (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id) :
    letI : Module ℂ V := complexModule J square
    Module.rank ℝ V = 2 * Module.rank ℂ V := by
  letI : Module ℂ V := complexModule J square
  letI : IsScalarTower ℝ ℂ V := ⟨by
    intro a z v
    change (ComplexAlgebra.complexLift J square (a • z)) v =
      a • ((ComplexAlgebra.complexLift J square z) v)
    rw [map_smul, LinearMap.smul_apply]⟩
  have tower := lift_rank_mul_lift_rank ℝ ℂ V
  rw [Complex.rank_real_complex'] at tower
  simpa only [Cardinal.lift_id'] using tower.symm

theorem cardinal_dimension_even (J : V →ₗ[ℝ] V) (square : J.comp J = -LinearMap.id) :
    ∃ dimension : Cardinal.{u}, Module.rank ℝ V = dimension + dimension := by
  letI : Module ℂ V := complexModule J square
  have dimension := dimension_doubling J square
  exact ⟨Module.rank ℂ V, by simpa only [two_mul] using dimension⟩

theorem generated_operator_algebra [Nontrivial V] (J : V →ₗ[ℝ] V)
    (square : J.comp J = -LinearMap.id) :
    Nonempty (ℂ ≃ₐ[ℝ] Algebra.adjoin ℝ {J}) := by
  exact ⟨ComplexAlgebra.generatedComplexEquiv J square⟩

noncomputable def complexQuarterTurn : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ Complex.I

theorem complexQuarterTurn_square : complexQuarterTurn.comp complexQuarterTurn =
    -LinearMap.id := by
  ext z
  simp [complexQuarterTurn, ← mul_assoc]

/-- Sharp minimality, the generated algebra, and the full multiplication law
are all derived for the same actual real-linear operator.
-/
theorem minimal_real_linear_completion [Nontrivial V] (J : V →ₗ[ℝ] V)
    (square : J.comp J = -LinearMap.id) :
    (∃ dimension : Cardinal.{u}, Module.rank ℝ V = dimension + dimension) ∧
    (2 ≤ Module.rank ℝ V) ∧
    (FiniteDimensional ℝ V → Even (Module.finrank ℝ V) ∧ 2 ≤ Module.finrank ℝ V) ∧
    (∀ e : V, e ≠ 0 → Module.finrank ℝ (realPlane J e) = 2) ∧
    Nonempty (ℂ ≃ₐ[ℝ] Algebra.adjoin ℝ {J}) ∧
    (∀ T : V →ₗ[ℝ] V, T ∈ Algebra.adjoin ℝ {J} ↔
      ∃ a b : ℝ, T = a • (1 : V →ₗ[ℝ] V) + b • J) ∧
    (∀ a b c d : ℝ,
      (a • (1 : V →ₗ[ℝ] V) + b • J) * (c • (1 : V →ₗ[ℝ] V) + d • J) =
        (a * c - b * d) • (1 : V →ₗ[ℝ] V) + (a * d + b * c) • J) ∧
    (Module.finrank ℝ ℂ = 2 ∧ complexQuarterTurn.comp complexQuarterTurn = -LinearMap.id) := by
  refine ⟨cardinal_dimension_even J square, cardinal_dimension_lower_bound J square,
    ?_, realPlane_dimension J square,
    generated_operator_algebra J square, ComplexAlgebra.generated_elements J square,
    ComplexAlgebra.generated_multiplication J square, Complex.finrank_real_complex,
    complexQuarterTurn_square⟩
  intro finite
  letI : FiniteDimensional ℝ V := finite
  exact ⟨even_dimension J square, finite_dimension_lower_bound J square⟩

theorem minimal_faithful_linear_package [Nontrivial V] (J : V →ₗ[ℝ] V)
    (square : J.comp J = -LinearMap.id) :
    (2 ≤ Module.rank ℝ V) ∧
    (FiniteDimensional ℝ V → 2 ≤ Module.finrank ℝ V) ∧
    (Module.finrank ℝ ℂ = 2 ∧ complexQuarterTurn.comp complexQuarterTurn = -LinearMap.id) ∧
    Nonempty (ℂ ≃ₐ[ℝ] Algebra.adjoin ℝ {J}) ∧
    (∀ T : V →ₗ[ℝ] V, T ∈ Algebra.adjoin ℝ {J} ↔
      ∃ a b : ℝ, T = a • (1 : V →ₗ[ℝ] V) + b • J) ∧
    (∀ a b c d : ℝ,
      (a • (1 : V →ₗ[ℝ] V) + b • J) * (c • (1 : V →ₗ[ℝ] V) + d • J) =
        (a * c - b * d) • (1 : V →ₗ[ℝ] V) + (a * d + b * c) • J) := by
  refine ⟨cardinal_dimension_lower_bound J square, ?_,
    ⟨Complex.finrank_real_complex, complexQuarterTurn_square⟩,
    generated_operator_algebra J square, ComplexAlgebra.generated_elements J square,
    ComplexAlgebra.generated_multiplication J square⟩
  intro finite
  letI : FiniteDimensional ℝ V := finite
  exact finite_dimension_lower_bound J square

/-- The nonzero-carrier assumption is essential for faithfulness: the zero
endomorphism of the zero space still satisfies the displayed square equation.
-/
theorem zero_carrier_has_no_faithful_completion :
    (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)).comp
      (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) = -LinearMap.id ∧
    ¬ ∃ f : ℂ →ₐ[ℝ] Module.End ℝ (Fin 0 → ℝ), Function.Injective f := by
  constructor
  · ext v i
    exact Fin.elim0 i
  · rintro ⟨f, injective⟩
    have same : f (0 : ℂ) = f 1 := Subsingleton.elim _ _
    exact zero_ne_one (injective same)

end SixBirdsSAU.Domain.ComplexCompletion
