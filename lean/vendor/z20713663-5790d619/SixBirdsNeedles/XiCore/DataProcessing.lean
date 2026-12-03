import SixBirdsNeedles.XiCore.Residual

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
local instance DataProcessing_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance DataProcessing_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance DataProcessing_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance DataProcessing_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H

theorem gram_comp (A : G →L[𝕜] H) (T : E →L[𝕜] G) :
    gram (A ∘L T) = A ∘L gram T ∘L A† := by
  simp only [gram, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

theorem dissolving_post_processing (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (A : G →L[𝕜] H) : xi (A ∘L D) L = A ∘L xi D L ∘L A† := by
  simp only [projection_identity, residualMap, ContinuousLinearMap.comp_assoc,
    ← gram_comp]

/-- Coarsening follows from optimality, without assuming a pseudoinverse comparison. -/
theorem native_coarsening (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (A : F →L[𝕜] H) : Loewner (xi D L) (xi D (A ∘L L)) := by
  have h := optimal_residual_le D L (decoder D (A ∘L L) ∘L A)
  rw [ContinuousLinearMap.comp_assoc, ← residual_eq_sub_decoder,
    ← projection_identity] at h
  exact h

/-- Injectivity is required only on the represented native range. -/
def Faithful (A : F →L[𝕜] H) (L : E →L[𝕜] F) : Prop :=
  ∀ y ∈ L.range, A y = 0 → y = 0

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 H] in
theorem faithful_ker (A : F →L[𝕜] H) (L : E →L[𝕜] F) (h : Faithful A L) :
    (A ∘L L).ker = L.ker := by
  ext x
  change A (L x) = 0 ↔ L x = 0
  exact ⟨h (L x) ⟨x, rfl⟩, fun hx => by simp [hx]⟩

theorem xi_eq_of_ker_eq (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H)
    (h : L.ker = M.ker) : xi D L = xi D M := by
  simp only [projection_identity, residualMap]
  congr 2
  exact congrArg (fun S : Submodule 𝕜 E => S.starProjection) h

theorem faithful_native_equality (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (A : F →L[𝕜] H) (h : Faithful A L) : xi D (A ∘L L) = xi D L :=
  xi_eq_of_ker_eq D _ _ (faithful_ker A L h)

/-- Native currency plus the irreducible residual equals the whole target currency. -/
theorem currency_decomposition (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    gram D = decoder D L ∘L gram L ∘L (decoder D L)† + xi D L := by
  have h := optimal_residual_identity D L 0
  simpa only [ContinuousLinearMap.zero_comp, sub_zero, zero_sub, gram,
    map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, add_comm] using h

theorem loewner_congr {S T : F →L[𝕜] F} (h : Loewner S T) (A : F →L[𝕜] G) :
    Loewner (A ∘L S ∘L A†) (A ∘L T ∘L A†) := by
  intro z
  simpa only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    using h ((A†) z)

/-- Budgets remain explicit application data; all algebraic bridge obligations are derived. -/
theorem adequacy_promotion (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (hL : Loewner (gram L) Theta) (hXi : Loewner (xi D L) Omega) :
    Loewner (gram D) (decoder D L ∘L Theta ∘L (decoder D L)† + Omega) := by
  intro z
  rw [currency_decomposition D L]
  simp only [ContinuousLinearMap.add_apply, inner_add_right, map_add]
  exact add_le_add (loewner_congr hL (decoder D L) z) (hXi z)

/-- A positive witness certifies exactly the failure of the declared budget. -/
theorem blind_spot_witness (D : E →L[𝕜] G) (L : E →L[𝕜] F) (Omega : G →L[𝕜] G) :
    ¬ Loewner (xi D L) Omega ↔ ∃ z, 0 < RCLike.re ⟪z, (xi D L - Omega) z⟫_𝕜 := by
  simp only [Loewner, not_forall, not_le, ContinuousLinearMap.sub_apply,
    inner_sub_right, map_sub, sub_pos]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 H] in
/-- Faithfulness is injectivity on the represented native range, not invertibility on the ambient space. -/
theorem faithful_iff_range_injective (A : F →L[𝕜] H) (L : E →L[𝕜] F) :
    Faithful A L ↔ Set.InjOn A (L.range : Set F) := by
  constructor
  · intro h x hx y hy hxy
    apply sub_eq_zero.mp
    apply h (x - y) (L.range.sub_mem hx hy)
    simp [hxy]
  · intro h y hy hz
    exact h hy L.range.zero_mem (by simpa using hz)

end SixBirdsNeedles.XiCore
