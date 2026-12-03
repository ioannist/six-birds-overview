import SixBirdsNeedles.XiCore.EnergyFactor
import SixBirdsNeedles.XiCore.DataProcessing

/-! The precise support-compressed pseudoinverse identity for faithful coordinates. -/
noncomputable section
open scoped InnerProductSpace InnerProduct
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance SupportSandwich_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance SupportSandwich_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance SupportSandwich_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G] in
/-- Faithful response coordinates preserve the minimum lift on the represented range. -/
theorem faithful_minimum_lift (T : E →L[𝕜] F) (A : F →L[𝕜] G) (hA : Faithful A T) :
    pinv (A ∘L T) ∘L A ∘L T.range.starProjection = pinv T := by
  rw [← comp_pinv T]
  simp only [← ContinuousLinearMap.comp_assoc]
  rw [ContinuousLinearMap.comp_assoc (pinv (A ∘L T)) A T, pinv_comp]
  ext y
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [faithful_ker A T hA]
  exact pinv_mem_ker_orthogonal T y

/-- The support sandwich is exact; the corresponding uncompressed identity need not hold. -/
theorem faithful_gram_sandwich (T : E →L[𝕜] F) (A : F →L[𝕜] G) (hA : Faithful A T) :
    T.range.starProjection ∘L A† ∘L pinv (gram (A ∘L T)) ∘L A ∘L T.range.starProjection =
      pinv (gram T) := by
  rw [pinv_gram, pinv_gram]
  have h := congrArg (fun B : F →L[𝕜] E => gram (B†)) (faithful_minimum_lift T A hA)
  simpa only [gram, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    adjoint_projection, ContinuousLinearMap.comp_assoc] using h

/-- Original PSD-currency form of the faithful support-sandwich identity. -/
theorem faithful_support_sandwich (K : F →L[𝕜] F) (hK : K.IsPositive)
    (A : F →L[𝕜] G) (hA : ∀ x ∈ K.range, A x = 0 → x = 0) :
    K.range.starProjection ∘L A† ∘L pinv (A ∘L K ∘L A†) ∘L A ∘L K.range.starProjection =
      pinv K := by
  let Q := energyFactor K hK
  have hr : Q.synthesis.range = K.range := (range_gram Q.synthesis).symm.trans
    (congrArg (fun T : F →L[𝕜] F => T.range) Q.gram_eq)
  have ha : Faithful A Q.synthesis := by
    intro x hx
    exact hA x (hr ▸ hx)
  have h := faithful_gram_sandwich Q.synthesis A ha
  simpa only [gram_comp, Q.gram_eq, hr] using h

end SixBirdsNeedles.XiCore
