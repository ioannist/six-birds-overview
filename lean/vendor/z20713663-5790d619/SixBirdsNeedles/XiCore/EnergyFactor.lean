import SixBirdsNeedles.XiCore.Gram
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
Every positive audit operator has a constructed finite-dimensional synthesis
factor. This provides energy coordinates even in the presence of null modes.
The existence theorem uses Mathlib's spectral theorem, not an assumed whitening
or an assumed inverse identity.
-/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
local instance EnergyFactor_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E

/-- Synthesis map associated to a finite frame. -/
def synthesis {m : ℕ} (u : Fin m → E) : EuclideanSpace 𝕜 (Fin m) →L[𝕜] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ i, v i • u i
    map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intro a x; simp [Finset.smul_sum, mul_smul]
  }

omit [FiniteDimensional 𝕜 E] in
@[simp] theorem synthesis_apply {m : ℕ} (u : Fin m → E) (v : EuclideanSpace 𝕜 (Fin m)) :
    synthesis (𝕜 := 𝕜) u v = ∑ i, v i • u i := rfl

omit [FiniteDimensional 𝕜 E] in
@[simp] theorem synthesis_single {m : ℕ} (u : Fin m → E) (i : Fin m) :
    synthesis (𝕜 := 𝕜) u (EuclideanSpace.single i (1 : 𝕜)) = u i := by
  classical
  simp [EuclideanSpace.single_apply, ite_smul]

@[simp] theorem adjoint_synthesis_apply {m : ℕ} (u : Fin m → E) (x : E) (i : Fin m) :
    (((synthesis (𝕜 := 𝕜) u)†) x) i = inner 𝕜 (u i) x := by
  calc
    (((synthesis (𝕜 := 𝕜) u)†) x) i = inner 𝕜 (EuclideanSpace.single i (1 : 𝕜)) (((synthesis (𝕜 := 𝕜) u)†) x) := by
      simp [EuclideanSpace.inner_single_left]
    _ = inner 𝕜 (u i) x := by rw [ContinuousLinearMap.adjoint_inner_right, synthesis_single]

 theorem gram_synthesis {m : ℕ} (u : Fin m → E) :
    gram (synthesis (𝕜 := 𝕜) u) = ∑ i, InnerProductSpace.rankOne 𝕜 (u i) (u i) := by
  ext x
  simp [gram, InnerProductSpace.rankOne_apply]

/-- Spectral construction of an energy factor for every PSD operator. -/
theorem exists_energy_factor (C : E →L[𝕜] E) (hC : C.IsPositive) :
    ∃ m, ∃ U : EuclideanSpace 𝕜 (Fin m) →L[𝕜] E, gram U = C := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hC
  exact ⟨m, synthesis (𝕜 := 𝕜) u, (gram_synthesis (𝕜 := 𝕜) u).trans hu.symm⟩

/-- An energy model, constructed by `energyFactor` from positivity alone. -/
structure EnergyFactor (C : E →L[𝕜] E) where
  dimension : ℕ
  synthesis : EuclideanSpace 𝕜 (Fin dimension) →L[𝕜] E
  gram_eq : gram synthesis = C

/-- No extra factorization hypothesis is needed in the public constructor. -/
def energyFactor (C : E →L[𝕜] E) (hC : C.IsPositive) : EnergyFactor C where
  dimension := Classical.choose (exists_energy_factor C hC)
  synthesis := Classical.choose (Classical.choose_spec (exists_energy_factor C hC))
  gram_eq := Classical.choose_spec (Classical.choose_spec (exists_energy_factor C hC))

end SixBirdsNeedles.XiCore
