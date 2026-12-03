import SixBirdsNeedles.MainCore.Confinement
import SixBirdsNeedles.MainCore.TraceBudget
import SixBirdsNeedles.XiCore.Bridges

/-! Constructed Young budgets, their actual operator traces, and nondegenerate splitting limits. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsNeedles.MainCore
open XiCore
variable {X Y ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A positive split is always defined after adding a positive regularizer to both traces. -/
def regularizedSplit (a b delta : ℝ) : ℝ := Real.sqrt (b + delta) / Real.sqrt (a + delta)

theorem regularized_split_bound {a b delta : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < delta) :
    0 < regularizedSplit a b delta ∧
      youngTrace a b (regularizedSplit a b delta) ≤
        (Real.sqrt (a + delta) + Real.sqrt (b + delta)) ^ 2 := by
  obtain ⟨ht, heq⟩ := youngTrace_optimum (add_pos_of_nonneg_of_pos ha hd)
    (add_pos_of_nonneg_of_pos hb hd)
  refine ⟨ht, ?_⟩
  calc
    youngTrace a b (regularizedSplit a b delta) ≤
        youngTrace (a + delta) (b + delta) (regularizedSplit a b delta) := by
      dsimp [youngTrace]
      have hpos : 0 < regularizedSplit a b delta := ht
      gcongr <;> linarith
    _ = _ := heq

/-- An explicit admissible splitting sequence, including zero traces, whose actual costs vanish. -/
theorem regularized_split_vanishes (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (halim : Tendsto a atTop (𝓝 0)) (hblim : Tendsto b atTop (𝓝 0)) :
    let t := fun n => regularizedSplit (a n) (b n) (1 / ((n : ℝ) + 1))
    (∀ n, 0 < t n) ∧ Tendsto (fun n => youngTrace (a n) (b n) (t n)) atTop (𝓝 0) := by
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < delta n := by dsimp [delta]; positivity
  have hbnd := fun n => regularized_split_bound (ha n) (hb n) (hd n)
  refine ⟨fun n => (hbnd n).1, ?_⟩
  have hdlim : Tendsto delta atTop (𝓝 0) := by
    simpa [delta, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu : Tendsto (fun n => (Real.sqrt (a n + delta n) + Real.sqrt (b n + delta n)) ^ 2)
      atTop (𝓝 0) := by
    simpa using ((halim.add hdlim).sqrt.add (hblim.add hdlim).sqrt).pow 2
  apply squeeze_zero _ (fun n => (hbnd n).2) hu
  intro n
  dsimp [youngTrace]
  have ht := (hbnd n).1
  exact add_nonneg (mul_nonneg (by linarith) (ha n))
    (mul_nonneg (by positivity) (hb n))

/-- The actual operator-valued source/error Young budget. -/
def youngBudget (A B : Y →L[ℝ] Y) (t : ℝ) : Y →L[ℝ] Y :=
  (1 + t) • A + (1 + t⁻¹) • B

omit [CompleteSpace Y] in
theorem positiveTrace_smul (b : HilbertBasis ι ℝ Y) (A : Y →L[ℝ] Y)
    {c : ℝ} (hc : 0 ≤ c) :
    positiveTrace b (c • A) = ENNReal.ofReal c * positiveTrace b A := by
  simp only [positiveTrace, ContinuousLinearMap.smul_apply, inner_smul_right,
    ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left]

omit [CompleteSpace Y] in
/-- Trace of the operator split, retaining both coefficients and any infinite contribution. -/
theorem youngBudget_trace (b : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) {t : ℝ} (ht : 0 < t) :
    positiveTrace b (youngBudget A B t) =
      ENNReal.ofReal (1 + t) * positiveTrace b A +
      ENNReal.ofReal (1 + t⁻¹) * positiveTrace b B := by
  have hca : 0 ≤ 1 + t := by linarith
  have hcb : 0 ≤ 1 + t⁻¹ := by positivity
  have hsmul (S : Y →L[ℝ] Y) (hS : Loewner 0 S) (c : ℝ) (hc : 0 ≤ c) : Loewner 0 (c • S) := by
    intro y
    have hs : 0 ≤ ⟪y, S y⟫_ℝ := by simpa using hS y
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero,
      ContinuousLinearMap.smul_apply, inner_smul_right, RCLike.re_to_real] using mul_nonneg hc hs
  rw [youngBudget, positiveTrace_add b _ _ (hsmul A hA _ hca) (hsmul B hB _ hcb),
    positiveTrace_smul b A hca, positiveTrace_smul b B hcb]

omit [CompleteSpace Y] in
/-- For finite nonnegative traces this is exactly the scalar objective previously optimized. -/
theorem youngBudget_trace_real (basis : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hatr : positiveTrace basis A = ENNReal.ofReal a)
    (hbtr : positiveTrace basis B = ENNReal.ofReal b) (ht : 0 < t) :
    positiveTrace basis (youngBudget A B t) = ENNReal.ofReal (youngTrace a b t) := by
  rw [youngBudget_trace basis A B hA hB ht, hatr, hbtr]
  have hc : 0 ≤ 1 + t := by linarith
  have hd : 0 ≤ 1 + t⁻¹ := by positivity
  simp only [youngTrace, ENNReal.ofReal_add (mul_nonneg hc ha) (mul_nonneg hd hb),
    ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hd]

omit [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- L2 responses are closed under actual addition, with the mixed term paid. -/
theorem integrable_norm_sq_add (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun x => ‖f x + g x‖ ^ 2) μ := by
  apply ((hf2.add hg2).const_mul 2).mono' ((hf.add hg).norm.pow 2)
  filter_upwards [] with x
  have h := norm_add_sq_young (f x) (g x) (t := 1) zero_lt_one
  simp only [inv_one] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖f x + g x‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)
  nlinarith

/-- The operator Young inequality is derived for the actual sum of response fields. -/
theorem objectLedger_add_young (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    {t : ℝ} (ht : 0 < t) :
    Loewner (objectLedger μ (fun x => f x + g x))
      (youngBudget (objectLedger μ f) (objectLedger μ g) t) := by
  intro y
  have hfg : AEStronglyMeasurable (fun x => f x + g x) μ := hf.add hg
  have hfg2 := integrable_norm_sq_add μ f g hf hg hf2 hg2
  change ⟪y, objectLedger μ (fun x => f x + g x) y⟫_ℝ ≤ _
  rw [objectLedger_quadratic μ _ hfg hfg2]
  simp only [youngBudget, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right, RCLike.re_to_real, objectLedger_quadratic μ f hf hf2,
    objectLedger_quadratic μ g hg hg2]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_coordinate_square μ f hf hf2 y).const_mul _)
      ((integrable_coordinate_square μ g hg hg2 y).const_mul _)]
  have hcoord : Integrable (fun x => (⟪y, f x⟫_ℝ + ⟪y, g x⟫_ℝ) ^ 2) μ := by
    simpa only [inner_add_right] using integrable_coordinate_square μ _ hfg hfg2 y
  apply integral_mono hcoord
    (((integrable_coordinate_square μ f hf hf2 y).const_mul (1 + t)).add
      ((integrable_coordinate_square μ g hg hg2 y).const_mul (1 + t⁻¹)))
  intro x
  have h := norm_add_sq_young (⟪y, f x⟫_ℝ) (⟪y, g x⟫_ℝ) ht
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The scalar objective is nonnegative on its actual admissible domain. -/
theorem youngTrace_nonneg {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    0 ≤ youngTrace a b t := by
  unfold youngTrace
  exact add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by positivity) hb)

omit [CompleteSpace Y] in
/-- The sharp scalar infimum is the infimum of the traces of the actual operator budgets. -/
theorem optimized_operator_trace (basis : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hatr : positiveTrace basis A = ENNReal.ofReal a)
    (hbtr : positiveTrace basis B = ENNReal.ofReal b) :
    sInf (Set.range (fun t : {t : ℝ // 0 < t} =>
      (positiveTrace basis (youngBudget A B t)).toReal)) = (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have heq : (fun t : {t : ℝ // 0 < t} => (positiveTrace basis (youngBudget A B t)).toReal) =
      (fun t : {t : ℝ // 0 < t} => youngTrace a b t) := by
    funext t
    rw [youngBudget_trace_real basis A B hA hB ha hb hatr hbtr t.property,
      ENNReal.toReal_ofReal (youngTrace_nonneg ha hb t.property)]
  rw [heq]
  exact optimized_trace_infimum ha hb

/-- Primitive source/error readouts and separate budgets derive the full defected ledger bound. -/
theorem split_ledger_budget (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (A B : Y →L[ℝ] Y) (hA : Loewner (objectLedger μ f) A)
    (hB : Loewner (objectLedger μ g) B) {t : ℝ} (ht : 0 < t) :
    Loewner (objectLedger μ (fun x => f x + g x)) (youngBudget A B t) := by
  intro y
  have hs := objectLedger_add_young μ f g hf hg hf2 hg2 ht y
  have ha := hA y
  have hb := hB y
  simp only [youngBudget, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right, RCLike.re_to_real] at hs ha hb ⊢
  have hca : 0 ≤ 1 + t := by linarith
  have hcb : 0 ≤ 1 + t⁻¹ := by positivity
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left ha hca) (mul_le_mul_of_nonneg_left hb hcb))

/-- The actual regularized operator budgets tend to zero and confine the original object measure.
Both trace sequences may hit zero; no nonexistent finite minimizer is selected. -/
theorem optimized_budget_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x)
    (A B : ℕ → Y →L[ℝ] Y) (hA : ∀ n, Loewner 0 (A n)) (hB : ∀ n, Loewner 0 (B n))
    (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hatr : ∀ n, positiveTrace basis (A n) = ENNReal.ofReal (a n))
    (hbtr : ∀ n, positiveTrace basis (B n) = ENNReal.ofReal (b n))
    (halim : Tendsto a atTop (𝓝 0)) (hblim : Tendsto b atTop (𝓝 0))
    (hdom : ∀ n t, 0 < t → Loewner (objectLedger μ f) (youngBudget (A n) (B n) t)) :
    μ {x | J x ≠ x} = 0 := by
  let t := fun n => regularizedSplit (a n) (b n) (1 / ((n : ℝ) + 1))
  obtain ⟨ht, hlim⟩ := regularized_split_vanishes a b ha hb halim hblim
  apply duality_confinement_master basis μ f J hf hf2 hsep
    (fun n => youngBudget (A n) (B n) (t n)) (fun n => hdom n _ (ht n))
  have heq : (fun n => positiveTrace basis (youngBudget (A n) (B n) (t n))) =
      (fun n => ENNReal.ofReal (youngTrace (a n) (b n) (t n))) := by
    funext n
    exact youngBudget_trace_real basis (A n) (B n) (hA n) (hB n) (ha n) (hb n)
      (hatr n) (hbtr n) (ht n)
  rw [heq]
  simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim

end SixBirdsNeedles.MainCore
