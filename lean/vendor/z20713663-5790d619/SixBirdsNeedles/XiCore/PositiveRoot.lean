import SixBirdsNeedles.XiCore.Energy
import Mathlib.Analysis.Matrix.Order

/-! The unique positive square root, transported from finite matrix functional calculus. -/
noncomputable section
open scoped InnerProduct InnerProductSpace MatrixOrder ComplexOrder
namespace SixBirdsNeedles.XiCore
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
local instance PositiveRoot_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E

/-- Canonical positive root via an orthonormal coordinate realization; uniqueness removes basis dependence. -/
def positiveRoot (C : E →L[𝕜] E) : E →L[𝕜] E :=
  let b := stdOrthonormalBasis 𝕜 E
  let e := LinearMap.toMatrixAlgEquiv b.toBasis
  (e.symm (CFC.sqrt (e C.toLinearMap))).toContinuousLinearMap

theorem positiveRoot_positive (C : E →L[𝕜] E) : (positiveRoot C).IsPositive := by
  let b := stdOrthonormalBasis 𝕜 E
  let e := LinearMap.toMatrixAlgEquiv b.toBasis
  change ((e.symm (CFC.sqrt (e C.toLinearMap))).toContinuousLinearMap).IsPositive
  rw [LinearMap.isPositive_toContinuousLinearMap_iff, ← LinearMap.posSemidef_toMatrix_iff b]
  change (e (e.symm (CFC.sqrt (e C.toLinearMap)))).PosSemidef
  rw [e.apply_symm_apply]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (e C.toLinearMap))

/-- The root is constructed from PSD energy, not assumed as an extra field. -/
theorem positiveRoot_square (C : E →L[𝕜] E) (hC : C.IsPositive) :
    positiveRoot C ∘L positiveRoot C = C := by
  let b := stdOrthonormalBasis 𝕜 E
  let e := LinearMap.toMatrixAlgEquiv b.toBasis
  have hp : 0 ≤ e C.toLinearMap := by
    apply Matrix.PosSemidef.nonneg
    exact (LinearMap.posSemidef_toMatrix_iff b).mpr hC.toLinearMap
  apply ContinuousLinearMap.coe_injective
  apply e.injective
  change e (e.symm (CFC.sqrt (e C.toLinearMap)) * e.symm (CFC.sqrt (e C.toLinearMap))) = _
  rw [map_mul, e.apply_symm_apply, CFC.sqrt_mul_sqrt_self _ hp]

/-- Uniqueness also certifies coordinate independence and the manuscript's named root. -/
theorem positiveRoot_unique (C R : E →L[𝕜] E) (hR : R.IsPositive) (hRR : R ∘L R = C) :
    positiveRoot C = R := by
  let b := stdOrthonormalBasis 𝕜 E
  let e := LinearMap.toMatrixAlgEquiv b.toBasis
  have hp : 0 ≤ e R.toLinearMap := by
    apply Matrix.PosSemidef.nonneg
    exact (LinearMap.posSemidef_toMatrix_iff b).mpr hR.toLinearMap
  have hs : e R.toLinearMap * e R.toLinearMap = e C.toLinearMap := by
    have hs0 : R.toLinearMap * R.toLinearMap = C.toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap hRR
    exact (map_mul e R.toLinearMap R.toLinearMap).symm.trans (congrArg e hs0)
  apply ContinuousLinearMap.coe_injective
  apply e.injective
  change e (e.symm (CFC.sqrt (e C.toLinearMap))) = e R.toLinearMap
  rw [e.apply_symm_apply]
  exact CFC.sqrt_unique hs hp

/-- The positive root is an energy factor on the original carrier. -/
theorem positiveRoot_gram (C : E →L[𝕜] E) (hC : C.IsPositive) : gram (positiveRoot C) = C := by
  rw [gram, (positiveRoot_positive C).isSelfAdjoint.adjoint_eq, positiveRoot_square C hC]

theorem positiveRoot_kernel (C : E →L[𝕜] E) (hC : C.IsPositive) :
    (positiveRoot C).ker = C.ker := by
  calc
    (positiveRoot C).ker = (gram (positiveRoot C)).ker := by
      rw [ker_gram, (positiveRoot_positive C).isSelfAdjoint.adjoint_eq]
    _ = C.ker := congrArg (fun T : E →L[𝕜] E => T.ker) (positiveRoot_gram C hC)

/-- The pseudoinverse of the root has exactly the paper's inverse-energy Gram. -/
theorem inverseRoot_gram (C : E →L[𝕜] E) (hC : C.IsPositive) :
    gram (pinv (positiveRoot C)) = pinv C := by
  have hs : (pinv (positiveRoot C))† = pinv (positiveRoot C) := by
    rw [← pinv_adjoint, (positiveRoot_positive C).isSelfAdjoint.adjoint_eq]
  calc
    gram (pinv (positiveRoot C)) = pinv (gram (positiveRoot C)) := by rw [pinv_gram, hs]
    _ = pinv C := congrArg pinv (positiveRoot_gram C hC)

end SixBirdsNeedles.XiCore
