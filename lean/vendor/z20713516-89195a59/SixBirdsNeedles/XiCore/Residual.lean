import SixBirdsNeedles.XiCore.Gram

/-! Xi as a Schur residual, with its orthogonal-projection representation derived. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance Residual_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Residual_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Residual_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- Quadratic-form order, usable also for rectangular congruences. -/
def Loewner (S T : G →L[𝕜] G) : Prop :=
  ∀ z, RCLike.re ⟪z, S z⟫_𝕜 ≤ RCLike.re ⟪z, T z⟫_𝕜

/-- The canonical decoder uses the constructed Moore–Penrose inverse. -/
def decoder (D : E →L[𝕜] G) (L : E →L[𝕜] F) : F →L[𝕜] G :=
  D ∘L L† ∘L pinv (gram L)

/-- The manuscript's Schur-complement definition, not an assumed projection factorization. -/
def xi (D : E →L[𝕜] G) (L : E →L[𝕜] F) : G →L[𝕜] G :=
  gram D - decoder D L ∘L L ∘L D†

/-- Target action on the information hidden by the native probe. -/
def residualMap (D : E →L[𝕜] G) (L : E →L[𝕜] F) : E →L[𝕜] G :=
  D ∘L L.ker.starProjection

theorem adjoint_projection (S : Submodule 𝕜 E) : S.starProjection† = S.starProjection :=
  isSelfAdjoint_starProjection S

omit [FiniteDimensional 𝕜 G] in
theorem decoder_comp (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    decoder D L ∘L L = D ∘L L.kerᗮ.starProjection := by
  simp only [decoder, ContinuousLinearMap.comp_assoc, adjoint_pinv_gram]

omit [FiniteDimensional 𝕜 G] in
theorem residual_eq_sub_decoder (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    residualMap D L = D - decoder D L ∘L L := by
  rw [decoder_comp, Submodule.starProjection_orthogonal, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_id]
  simp [residualMap]

/-- Orthogonal-projection identity, including positivity via the Gram factorization. -/
theorem projection_identity (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi D L = gram (residualMap D L) := by
  have hp : L.ker.starProjection ∘L L.ker.starProjection = L.ker.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le le_rfl
  rw [xi, ← ContinuousLinearMap.comp_assoc (decoder D L), decoder_comp,
    Submodule.starProjection_orthogonal]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_id]
  simp only [gram, residualMap, ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc L.ker.starProjection L.ker.starProjection, hp]
  abel

theorem gram_quadratic (T : E →L[𝕜] G) (z : G) :
    RCLike.re ⟪z, gram T z⟫_𝕜 = ‖(T†) z‖ ^ 2 := by
  change RCLike.re (inner 𝕜 z (T ((T†) z))) = _
  rw [← T.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp

theorem xi_nonneg (D : E →L[𝕜] G) (L : E →L[𝕜] F) : Loewner 0 (xi D L) := by
  intro z
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero]
  rw [projection_identity, gram_quadratic]
  positivity

theorem gram_eq_zero_iff (T : E →L[𝕜] G) : gram T = 0 ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, gram]⟩
  have ha : T† = 0 := by
    ext z
    have hn := gram_quadratic T z
    rw [h] at hn
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm)
  have := congrArg ContinuousLinearMap.adjoint ha
  simpa using this

/-- All four exact-adequacy conditions, proved without equivalence hypotheses. -/
theorem exact_adequacy (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    (xi D L = 0 ↔ D = decoder D L ∘L L) ∧
    (D = decoder D L ∘L L ↔ ∃ A : F →L[𝕜] G, D = A ∘L L) ∧
    ((∃ A : F →L[𝕜] G, D = A ∘L L) ↔ L.ker ≤ D.ker) := by
  have hzero : xi D L = 0 ↔ residualMap D L = 0 := by
    rw [projection_identity, gram_eq_zero_iff]
  have hker : residualMap D L = 0 ↔ L.ker ≤ D.ker := by
    refine ⟨fun h x hx => ?_, fun h => ?_⟩
    · have hh := congrArg (fun T : E →L[𝕜] G => T x) h
      simpa [residualMap, Submodule.starProjection_eq_self_iff.mpr hx] using hh
    · ext x
      exact h (L.ker.starProjection_apply_mem x)
  have hdec : xi D L = 0 ↔ D = decoder D L ∘L L := by
    rw [hzero, residual_eq_sub_decoder, sub_eq_zero]
  refine ⟨hdec, ⟨fun h => ⟨_, h⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, hA⟩
    apply hdec.mp
    apply hzero.mpr
    apply hker.mpr
    intro x hx
    change D x = 0
    rw [hA, ContinuousLinearMap.comp_apply]
    change L x = 0 at hx
    simp [hx]
  · rintro ⟨A, hA⟩ x hx
    change D x = 0
    rw [hA, ContinuousLinearMap.comp_apply]
    change L x = 0 at hx
    simp [hx]
  · intro h
    exact ⟨_, hdec.mp (hzero.mpr (hker.mpr h))⟩

omit [FiniteDimensional 𝕜 F] in
theorem native_comp_kernel_projection (L : E →L[𝕜] F) :
    L ∘L L.ker.starProjection = 0 := by
  ext x
  exact L.ker.starProjection_apply_mem x

theorem kernel_projection_comp_adjoint (L : E →L[𝕜] F) :
    L.ker.starProjection ∘L L† = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (native_comp_kernel_projection L)
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_projection,
    map_zero] using h

/-- Orthogonality eliminates the mixed terms; it is proved for the actual residual maps. -/
theorem residual_cross_native (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : F →L[𝕜] G) :
    residualMap D L ∘L (A ∘L L)† = 0 := by
  simp only [residualMap, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc L.ker.starProjection (L†),
    kernel_projection_comp_adjoint, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

theorem gram_sub_of_orthogonal (X Y : E →L[𝕜] G) (h : X ∘L Y† = 0) :
    gram (X - Y) = gram X + gram Y := by
  have h' : Y ∘L X† = 0 := by
    have hh := congrArg ContinuousLinearMap.adjoint h
    simpa using hh
  simp only [gram, map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    h, h', sub_zero, zero_sub, sub_neg_eq_add]

/-- Exact operator Pythagoras: every decoder error splits into unavoidable and excess currency. -/
theorem optimal_residual_identity (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (A : F →L[𝕜] G) :
    gram (D - A ∘L L) = xi D L + gram ((A - decoder D L) ∘L L) := by
  have h : D - A ∘L L = residualMap D L - (A - decoder D L) ∘L L := by
    rw [residual_eq_sub_decoder, ContinuousLinearMap.sub_comp]
    abel
  rw [h, gram_sub_of_orthogonal _ _ (residual_cross_native D L _), projection_identity]

/-- The decoder attains the least residual in quadratic-form/Loewner order. -/
theorem optimal_residual_le (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (A : F →L[𝕜] G) : Loewner (xi D L) (gram (D - A ∘L L)) := by
  intro z
  rw [optimal_residual_identity]
  simp only [ContinuousLinearMap.add_apply, inner_add_right, map_add]
  have h := sq_nonneg ‖(((A - decoder D L) ∘L L)†) z‖
  rw [gram_quadratic]
  exact le_add_of_nonneg_right h

end SixBirdsNeedles.XiCore
