import SixBirdsNeedles.XiCore.DataProcessing
import SixBirdsNeedles.XiCore.FiniteReadout
import SixBirdsNeedles.XiCore.Ladders

/-! Operator-level landing of the ladder calculus in a declared common response space. -/
noncomputable section
open Filter
open scoped InnerProduct InnerProductSpace Topology
namespace SixBirdsNeedles.XiCore
variable {𝕜 G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance OperatorLadders_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

omit [FiniteDimensional 𝕜 G] in
private theorem quadratic_smul (c : ℝ) (T : G →L[𝕜] G) (z : G) :
    RCLike.re ⟪z, ((c : 𝕜) • T) z⟫_𝕜 = c * RCLike.re ⟪z, T z⟫_𝕜 := by
  simp [inner_smul_right, RCLike.mul_re]

omit [FiniteDimensional 𝕜 G] in
/-- One operator budget controls every delivered stage. It includes all propagated defects. -/
theorem operator_ladder_bound (X E : ℕ → G →L[𝕜] G) (a : ℕ → ℝ)
    (hX : Loewner 0 (X 0)) (hE : ∀ j, Loewner 0 (E j)) (ha : ∀ j, 0 ≤ a j)
    (hstep : ∀ j, Loewner (X (j + 1)) ((a j : 𝕜) • X j + E j))
    {P : ℝ} (hP : 0 ≤ P) (hw : ∀ i n, i ≤ n → Ladders.weight a i n ≤ P)
    (B : G →L[𝕜] G) (hB : ∀ n, Loewner (∑ j ∈ Finset.range n, E j) B) (n : ℕ) :
    Loewner (X n) ((P : 𝕜) • (X 0 + B)) := by
  intro z
  let r := fun n => RCLike.re ⟪z, X n z⟫_𝕜
  let e := fun n => RCLike.re ⟪z, E n z⟫_𝕜
  have he : ∀ j, 0 ≤ e j := by
    intro j
    simpa [e] using hE j z
  have hr : 0 ≤ r 0 := by simpa [r] using hX z
  have hs : ∀ j, r (j + 1) ≤ a j * r j + e j := by
    intro j
    simpa only [r, e, ContinuousLinearMap.add_apply, inner_add_right, map_add,
      quadratic_smul] using hstep j z
  have hb : ∀ m, ∑ j ∈ Finset.range m, e j ≤ RCLike.re ⟪z, B z⟫_𝕜 := by
    intro m
    simpa only [e, ContinuousLinearMap.sum_apply, inner_sum, map_sum] using hB m z
  have h := Ladders.uniform_bound r a e ha he hr hs hP hw hb n
  simpa only [r, quadratic_smul, ContinuousLinearMap.add_apply, inner_add_right, map_add] using h

omit [FiniteDimensional 𝕜 G] in
/-- Initial currency and each defect propagate with their exact ladder weights. -/
theorem operator_ladder_propagation (X E : ℕ → G →L[𝕜] G) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hstep : ∀ j, Loewner (X (j + 1)) ((a j : 𝕜) • X j + E j)) (n : ℕ) :
    Loewner (X n) (((Ladders.weight a 0 n : ℝ) : 𝕜) • X 0 +
      ∑ j ∈ Finset.range n, ((Ladders.weight a (j + 1) n : ℝ) : 𝕜) • E j) := by
  intro z
  let r := fun m => RCLike.re ⟪z, X m z⟫_𝕜
  let e := fun m => RCLike.re ⟪z, E m z⟫_𝕜
  have hs : ∀ j, r (j + 1) ≤ a j * r j + e j := by
    intro j
    simpa only [r, e, ContinuousLinearMap.add_apply, inner_add_right, map_add,
      quadratic_smul] using hstep j z
  have h := Ladders.propagation_bound r a e ha hs n
  simpa only [r, e, Ladders.accumulated, quadratic_smul,
    ContinuousLinearMap.add_apply, inner_add_right, map_add,
    ContinuousLinearMap.sum_apply, inner_sum, map_sum] using h

omit [FiniteDimensional 𝕜 G] in
/-- Defect collapse for every quadratic readout in the fixed common response space. -/
theorem operator_ladder_quadratic_collapse (X E : ℕ → G →L[𝕜] G) (a : ℕ → ℝ)
    (hX : ∀ n, Loewner 0 (X n)) (hE : ∀ j, Loewner 0 (E j))
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hstep : ∀ j, Loewner (X (j + 1)) ((a j : 𝕜) • X j + E j))
    (he : ∀ z, Summable (fun j => RCLike.re ⟪z, E j z⟫_𝕜))
    (hforget : ∀ i, Tendsto (Ladders.weight a i) atTop (𝓝 0)) (z : G) :
    Tendsto (fun n => RCLike.re ⟪z, X n z⟫_𝕜) atTop (𝓝 0) := by
  apply Ladders.collapse _ a (fun j => RCLike.re ⟪z, E j z⟫_𝕜)
  · intro n
    simpa using hX n z
  · exact ha0
  · exact ha1
  · intro j
    simpa using hE j z
  · exact he z
  · exact hforget
  · intro j
    simpa only [ContinuousLinearMap.add_apply, inner_add_right, map_add, quadratic_smul]
      using hstep j z

/-- An actual left inverse gives an exact return of a transported quadratic currency.
Without this (or an appropriate weaker return bound), the common-space bound alone
says nothing about a stronger original readout. -/
theorem exact_currency_return (X S B : G →L[𝕜] G)
    (hBS : B ∘L S = ContinuousLinearMap.id 𝕜 G) :
    B ∘L (S ∘L X ∘L S†) ∘L B† = X := by
  have hSB : S† ∘L B† = ContinuousLinearMap.id 𝕜 G := by
    have h := congrArg ContinuousLinearMap.adjoint hBS
    simpa using h
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc B S, hBS, ContinuousLinearMap.id_comp,
    hSB, ContinuousLinearMap.comp_id]

/-- The ladder lands in operator norm, not just in scalar readouts, on a fixed finite space. -/
theorem operator_ladder_collapse (X E : ℕ → G →L[𝕜] G) (a : ℕ → ℝ)
    (hX : ∀ n, (X n).IsPositive) (hE : ∀ j, Loewner 0 (E j))
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hstep : ∀ j, Loewner (X (j + 1)) ((a j : 𝕜) • X j + E j))
    (he : ∀ z, Summable (fun j => RCLike.re ⟪z, E j z⟫_𝕜))
    (hforget : ∀ i, Tendsto (Ladders.weight a i) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 0) := by
  apply positive_quadratic_tendsto_zero X hX
  apply operator_ladder_quadratic_collapse X E a _ hE ha0 ha1 hstep he hforget
  intro n z
  simpa using (hX n).re_inner_nonneg_right z

/-- Quantitative return cost: its uniformity must be checked for a staged application. -/
theorem currency_return_norm (X S B : G →L[𝕜] G)
    (hBS : B ∘L S = ContinuousLinearMap.id 𝕜 G) :
    ‖X‖ ≤ ‖B‖ ^ 2 * ‖S ∘L X ∘L S†‖ := by
  let Y := S ∘L X ∘L S†
  calc
    ‖X‖ = ‖B ∘L Y ∘L B†‖ := congrArg norm (exact_currency_return X S B hBS).symm
    _ ≤ ‖B‖ * ‖Y ∘L B†‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B‖ * (‖Y‖ * ‖B†‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖B‖ ^ 2 * ‖S ∘L X ∘L S†‖ := by rw [LinearIsometryEquiv.norm_map]; dsimp [Y]; ring

/-- A uniformly bounded family of actual return maps transports convergence back to original currencies. -/
theorem uniform_currency_return (X S B : ℕ → G →L[𝕜] G)
    (hBS : ∀ n, B n ∘L S n = ContinuousLinearMap.id 𝕜 G)
    {M : ℝ} (hbound : ∀ n, ‖B n‖ ≤ M)
    (hdelivered : Tendsto (fun n => S n ∘L X n ∘L (S n)†) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => (currency_return_norm (X n) (S n) (B n) (hBS n)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2) (norm_nonneg _)))
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp hdelivered).const_mul (M ^ 2)
  simpa using h

section
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance OperatorLadders_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance OperatorLadders_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

/-- The common-space recurrence is derived when the delivery maps actually
intertwine the stage transport. This is the compatibility required by the appendix. -/
theorem delivered_ladder_step (X : E →L[𝕜] E) (Xnext Error : F →L[𝕜] F)
    (A : E →L[𝕜] F) (S : E →L[𝕜] G) (Snext : F →L[𝕜] G) (a : ℝ)
    (hstep : Loewner Xnext ((a : 𝕜) • (A ∘L X ∘L A†) + Error))
    (hcompat : Snext ∘L A = S) :
    Loewner (Snext ∘L Xnext ∘L Snext†)
      ((a : 𝕜) • (S ∘L X ∘L S†) + Snext ∘L Error ∘L Snext†) := by
  have h := loewner_congr hstep Snext
  have hadj : A† ∘L Snext† = S† := by
    have hh := congrArg ContinuousLinearMap.adjoint hcompat
    simpa only [ContinuousLinearMap.adjoint_comp] using hh
  have heq : Snext ∘L ((a : 𝕜) • (A ∘L X ∘L A†) + Error) ∘L Snext† =
      (a : 𝕜) • (S ∘L X ∘L S†) + Snext ∘L Error ∘L Snext† := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc Snext A, hcompat, hadj]
  rw [heq] at h
  exact h
end

end SixBirdsNeedles.XiCore
