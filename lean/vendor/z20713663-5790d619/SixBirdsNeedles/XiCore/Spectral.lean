import SixBirdsNeedles.XiCore.Residual
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! The correctly normalized spectral endpoint; a nontrivial response space is explicit. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance Spectral_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Spectral_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Spectral_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- The signed unit-vector maximum is attained at an eigenvector. The empty-sphere
case is excluded explicitly, rather than assigning a fictitious largest eigenvalue. -/
theorem spectral_maximum [Nontrivial G] (T : G →L[𝕜] G) (hT : IsSelfAdjoint T) :
    ∃ (lambda : ℝ) (z : G), ‖z‖ = 1 ∧ T z = (lambda : 𝕜) • z ∧
      RCLike.re ⟪z, T z⟫_𝕜 = lambda ∧
      ∀ y : G, ‖y‖ = 1 → RCLike.re ⟪y, T y⟫_𝕜 ≤ lambda := by
  haveI := FiniteDimensional.proper_rclike 𝕜 G
  obtain ⟨⟨w, hw⟩⟩ := NormedSpace.sphere_nonempty_rclike (E := G) (𝕜 := 𝕜) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : G) 1).exists_isMaxOn ⟨w, hw⟩
    T.reApplyInnerSelf_continuous.continuousOn
  have hn : ‖z‖ = 1 := by simpa using hz
  have hm' : IsMaxOn T.reApplyInnerSelf (Metric.sphere (0 : G) ‖z‖) z := by
    simpa only [hn] using hm
  have he := hT.eq_smul_self_of_isLocalExtrOn (Or.inr hm'.localize)
  refine ⟨T.reApplyInnerSelf z, z, hn, ?_, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.rayleighQuotient, hn, one_pow, div_one] using he
  · exact inner_re_symm z (T z)
  · intro y hy
    have hy' : y ∈ Metric.sphere (0 : G) 1 := by simpa using hy
    simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm] using hm hy'

theorem xi_selfAdjoint (D : E →L[𝕜] G) (L : E →L[𝕜] F) : IsSelfAdjoint (xi D L) := by
  change (xi D L)† = xi D L
  simp only [projection_identity, adjoint_gram]

/-- Spectral blind-spot endpoint for a Hermitian budget, over unit recombinations. -/
theorem blind_spot_maximum [Nontrivial G] (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (Omega : G →L[𝕜] G) (hOmega : IsSelfAdjoint Omega) :
    ∃ (lambda : ℝ) (z : G), ‖z‖ = 1 ∧ (xi D L - Omega) z = (lambda : 𝕜) • z ∧
      RCLike.re ⟪z, (xi D L - Omega) z⟫_𝕜 = lambda ∧
      ∀ y : G, ‖y‖ = 1 → RCLike.re ⟪y, (xi D L - Omega) y⟫_𝕜 ≤ lambda :=
  spectral_maximum _ ((xi_selfAdjoint D L).sub hOmega)

omit [FiniteDimensional 𝕜 G] in
/-- The unit-vector maximum dominates every real eigenvalue, making the
largest-eigenvalue meaning of the spectral endpoint explicit. -/
theorem eigenvalue_le_unit_maximum (T : G →L[𝕜] G) {lambda mu : ℝ}
    (hmax : ∀ z : G, ‖z‖ = 1 → RCLike.re ⟪z, T z⟫_𝕜 ≤ lambda)
    {y : G} (hy : y ≠ 0) (heig : T y = (mu : 𝕜) • y) : mu ≤ lambda := by
  let z := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hz : ‖z‖ = 1 := by
    simp [z, norm_smul, hn]
  have he : T z = (mu : 𝕜) • z := by
    simp only [z, map_smul, heig, smul_smul]
    congr 1
    ring
  have h := hmax z hz
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hz] at h
  simpa using h

end SixBirdsNeedles.XiCore
