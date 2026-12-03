import SixBirdsNeedles.XiCore.EnergyFactor
import SixBirdsNeedles.XiCore.DataProcessing
import Mathlib.Data.ENNReal.Real

/-! Exact return from normalized probe calculus to arbitrary PSD audit energy. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance Energy_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Energy_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

def auditCost (C : E →L[𝕜] E) (x : E) : ℝ := RCLike.re ⟪x, C x⟫_𝕜

def NullLegal (C : E →L[𝕜] E) (P : E →L[𝕜] F) : Prop := C.ker ≤ P.ker

namespace EnergyFactor
variable {C : E →L[𝕜] E} (Q : EnergyFactor C)

/-- A right-to-left energy coordinate map with null modes explicitly projected away. -/
def coordinates : EuclideanSpace 𝕜 (Fin Q.dimension) →L[𝕜] E := pinv (Q.synthesis†)

def scaled (P : E →L[𝕜] F) : EuclideanSpace 𝕜 (Fin Q.dimension) →L[𝕜] F :=
  P ∘L Q.coordinates

theorem coordinates_gram : gram Q.coordinates = pinv C := by
  rw [coordinates, pinv_adjoint, ← pinv_gram, Q.gram_eq]

theorem kernel_analysis : (Q.synthesis†).ker = C.ker := by
  rw [← ker_gram, Q.gram_eq]

theorem cost_eq_norm (x : E) : auditCost C x = ‖(Q.synthesis†) x‖ ^ 2 := by
  simpa only [auditCost, Q.gram_eq] using gram_quadratic Q.synthesis x

theorem scaled_currency (P : E →L[𝕜] F) :
    gram (Q.scaled P) = P ∘L pinv C ∘L P† := by
  rw [scaled, gram_comp, coordinates_gram]

omit [FiniteDimensional 𝕜 F] in
/-- Null legality is the precise return condition; it is not discarded by smoothing. -/
theorem scaled_analysis (P : E →L[𝕜] F) (hP : NullLegal C P) (x : E) :
    Q.scaled P ((Q.synthesis†) x) = P x := by
  change P (pinv (Q.synthesis†) ((Q.synthesis†) x)) = P x
  rw [pinv_apply, Submodule.starProjection_orthogonal_val, map_sub]
  have hx : P ((Q.synthesis†).ker.starProjection x) = 0 := by
    apply hP
    rw [← Q.kernel_analysis]
    exact (Q.synthesis†).ker.starProjection_apply_mem x
  rw [hx, sub_zero]

omit [FiniteDimensional 𝕜 F] in
theorem scaled_range (P : E →L[𝕜] F) (hP : NullLegal C P) :
    (Q.scaled P).range = P.range := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨Q.coordinates w, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(Q.synthesis†) x, Q.scaled_analysis P hP x⟩

include Q in
/-- The exact minimum on the original carrier, with attainment and all competitors checked. -/
theorem minimum_spend (P : E →L[𝕜] F) (hP : NullLegal C P) {z : F} (hz : z ∈ P.range) :
    ∃ x, P x = z ∧ auditCost C x =
      RCLike.re ⟪z, pinv (P ∘L pinv C ∘L P†) z⟫_𝕜 ∧
      ∀ y, P y = z → auditCost C x ≤ auditCost C y := by
  have hz' : z ∈ (Q.scaled P).range := by rw [Q.scaled_range P hP]; exact hz
  let w := pinv (Q.scaled P) z
  let x := Q.coordinates w
  have hw := pinv_minimum_norm (Q.scaled P) hz'
  have hx : P x = z := hw.1
  have hlower (y : E) (hy : P y = z) : ‖w‖ ^ 2 ≤ auditCost C y := by
    rw [Q.cost_eq_norm]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact hw.2 ((Q.synthesis†) y) ((Q.scaled_analysis P hP y).trans hy)
  have hupper : auditCost C x ≤ ‖w‖ ^ 2 := by
    rw [Q.cost_eq_norm]
    change ‖(Q.synthesis†) (pinv (Q.synthesis†) w)‖ ^ 2 ≤ ‖w‖ ^ 2
    rw [apply_pinv]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Q.synthesis†).range.norm_starProjection_apply_le w) 2
  have heq : auditCost C x = ‖w‖ ^ 2 := le_antisymm hupper (hlower x hx)
  refine ⟨x, hx, ?_, fun y hy => heq ▸ hlower y hy⟩
  rw [heq, ← minimum_spend_gram (Q.scaled P) hz', Q.scaled_currency]

end EnergyFactor

/-- Infeasible responses have infinite spend, rather than a fictitious pseudoinverse value. -/
def minimumSpend (C : E →L[𝕜] E) (P : E →L[𝕜] F) (z : F) : ℝ≥0∞ :=
  ⨅ x : {x : E // P x = z}, ENNReal.ofReal (auditCost C x)

/-- Full finite-branch duality for arbitrary PSD energy, with no supplied inverse/factor. -/
theorem minimum_spend_duality (C : E →L[𝕜] E) (hC : C.IsPositive)
    (P : E →L[𝕜] F) (hP : NullLegal C P) {z : F} (hz : z ∈ P.range) :
    minimumSpend C P z = ENNReal.ofReal (RCLike.re ⟪z, pinv (P ∘L pinv C ∘L P†) z⟫_𝕜) := by
  obtain ⟨x, hx, heq, hmin⟩ := (energyFactor C hC).minimum_spend P hP hz
  apply le_antisymm
  · exact iInf_le_of_le ⟨x, hx⟩ (le_of_eq (congrArg ENNReal.ofReal heq))
  · apply le_iInf
    intro y
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal (hmin y y.property)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Full infeasible branch, independently of positivity or legality assumptions. -/
theorem minimum_spend_off_range (C : E →L[𝕜] E) (P : E →L[𝕜] F)
    {z : F} (hz : z ∉ P.range) : minimumSpend C P z = ⊤ := by
  haveI : IsEmpty {x : E // P x = z} := ⟨fun x => hz ⟨x, x.property⟩⟩
  simp [minimumSpend]

/-- Zero audit cost is exactly the null space, for arbitrary PSD audit energy. -/
theorem auditCost_zero_iff (C : E →L[𝕜] E) (hC : C.IsPositive) (x : E) :
    auditCost C x = 0 ↔ x ∈ C.ker := by
  let Q := energyFactor C hC
  rw [Q.cost_eq_norm, sq_eq_zero_iff, norm_eq_zero]
  change x ∈ (Q.synthesis†).ker ↔ x ∈ C.ker
  rw [Q.kernel_analysis]

/-- The restricted audit form is strictly positive on the legal support. -/
theorem auditCost_positive_on_support (C : E →L[𝕜] E) (hC : C.IsPositive)
    {x : E} (hx : x ∈ C.kerᗮ) (hne : x ≠ 0) : 0 < auditCost C x := by
  have hn : 0 ≤ auditCost C x := hC.re_inner_nonneg_right x
  apply lt_of_le_of_ne hn
  intro h
  have hk := (auditCost_zero_iff C hC x).mp h.symm
  have hz : x ∈ (⊥ : Submodule 𝕜 E) := by
    rw [← C.ker.inf_orthogonal_eq_bot]
    exact ⟨hk, hx⟩
  exact hne hz

/-- On the legal support the pseudoinverse is a genuine inverse. -/
theorem audit_inverse_on_support (C : E →L[𝕜] E) (hC : C.IsPositive)
    {x : E} (hx : x ∈ C.kerᗮ) : pinv C (C x) = x ∧ C (pinv C x) = x := by
  have hs : C† = C := hC.isSelfAdjoint
  have hr : C.kerᗮ = C.range := by
    rw [ContinuousLinearMap.orthogonal_ker, hs, Submodule.topologicalClosure_eq_self]
  refine ⟨?_, ?_⟩
  · rw [pinv_apply]
    exact Submodule.starProjection_eq_self_iff.mpr hx
  · rw [apply_pinv]
    exact Submodule.starProjection_eq_self_iff.mpr (hr ▸ hx)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- If a probe sees a null mode, zero-cost responses are unbounded. The finite
pseudoinverse expression must therefore not be interpreted as a capacity. -/
theorem null_mode_unbounded (C : E →L[𝕜] E) (P : E →L[𝕜] F)
    {x : E} (hx : C x = 0) (hP : P x ≠ 0) (R : ℝ) :
    ∃ y, C y = 0 ∧ auditCost C y = 0 ∧ R < ‖P y‖ := by
  have hn : 0 < ‖P x‖ := norm_pos_iff.mpr hP
  let t : ℝ := (max R 0 + 1) / ‖P x‖
  have ht : 0 < t := div_pos (by positivity) hn
  refine ⟨(t : 𝕜) • x, by simp [hx], ?_, ?_⟩
  · simp [auditCost, hx]
  · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_cancel₀ _ hn.ne']
    exact lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one

/-- The inverse is zero on the audit null space; it does not assign a finite
physical capacity to a null-illegal probe. -/
theorem audit_inverse_on_kernel (C : E →L[𝕜] E) (hC : C.IsPositive)
    {x : E} (hx : x ∈ C.ker) : pinv C x = 0 := by
  have hs : C† = C := hC.isSelfAdjoint
  have hr : x ∈ C.rangeᗮ := by
    rw [ContinuousLinearMap.orthogonal_range, hs]
    exact hx
  have hp : C.range.orthogonalProjection x = 0 :=
    (C.range.orthogonalProjection_eq_zero_iff).mpr hr
  simp [pinv, hp]

open Classical in
/-- Both branches of minimum-spend duality in a single original-energy contract. -/
theorem minimum_spend_duality_full (C : E →L[𝕜] E) (hC : C.IsPositive)
    (P : E →L[𝕜] F) (hP : NullLegal C P) (z : F) :
    minimumSpend C P z = if z ∈ P.range then
      ENNReal.ofReal (RCLike.re ⟪z, pinv (P ∘L pinv C ∘L P†) z⟫_𝕜) else ⊤ := by
  classical
  split_ifs with hz
  · exact minimum_spend_duality C hC P hP hz
  · exact minimum_spend_off_range C P hz

end SixBirdsNeedles.XiCore
