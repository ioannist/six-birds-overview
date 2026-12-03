import SixBirdsNeedles.MainCore.DefectBudget
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Ambient exhaustion from actual responses and strongly convergent contractions.
The error ledger is constructed, its trace limit is proved from L2 convergence,
and the mixed term is paid before returning to the original object measure. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsNeedles.MainCore
open XiCore
variable {X Y Z ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

omit [CompleteSpace Y] [CompleteSpace Z] in
/-- Bounded linear response transport preserves the actual L2 integrability contract. -/
theorem integrable_norm_sq_clm (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (T : Y →L[ℝ] Z) : Integrable (fun x => ‖T (f x)‖ ^ 2) μ := by
  apply (hf2.const_mul (‖T‖ ^ 2)).mono' ((T.continuous.comp_aestronglyMeasurable hf).norm.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖T (f x)‖ ^ 2 ≤ (‖T‖ * ‖f x‖) ^ 2 := by
      gcongr
      exact T.le_opNorm (f x)
    _ = ‖T‖ ^ 2 * ‖f x‖ ^ 2 := mul_pow _ _ _

/-- The ledger of the actual transported response is the operator congruence.
This holds for arbitrary complete real Hilbert spaces, not just finite windows. -/
theorem objectLedger_transport (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (T : Y →L[ℝ] Z) :
    objectLedger μ (fun x => T (f x)) = T ∘L objectLedger μ f ∘L T† := by
  have hTf := T.continuous.comp_aestronglyMeasurable hf
  have hTf2 := integrable_norm_sq_clm μ f hf hf2 T
  ext z
  apply ext_inner_left ℝ
  intro y
  simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    objectLedger_inner μ _ hTf hTf2, objectLedger_inner μ f hf hf2]

omit [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- The actual approximation error has a positive integrable ledger. -/
theorem integrable_norm_sq_error (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    Integrable (fun x => ‖f x - g x‖ ^ 2) μ := by
  simpa only [sub_eq_add_neg, norm_neg] using
    integrable_norm_sq_add μ f (fun x => -g x) hf hg.neg hf2 (by simpa using hg2)

/-- Every L2 approximation constructs the ambient Young bound, including the mixed term. -/
theorem approximation_ledger_bound (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    Loewner (objectLedger μ f)
      (youngBudget (objectLedger μ g) (objectLedger μ (fun x => f x - g x)) t) := by
  simpa only [add_sub_cancel] using objectLedger_add_young μ g (fun x => f x - g x)
    hg (hf.sub hg) hg2 (integrable_norm_sq_error μ f g hf hg hf2 hg2) ht

/-- L2 approximation error controls the exact trace of the constructed error ledger. -/
theorem error_ledger_trace (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    positiveTrace basis (objectLedger μ (fun x => f x - g x)) =
      ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [objectLedger_trace basis μ (fun x => f x - g x) (hf.sub hg)
    (integrable_norm_sq_error μ f g hf hg hf2 hg2)]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_sq_error μ f g hf hg hf2 hg2)
    (Eventually.of_forall fun x => sq_nonneg _)).symm

omit [CompleteSpace Y] in
/-- Strongly convergent contractions give L2 convergence of the actual errors.
The estimate is dominated by 4‖f‖²; neither finite rank nor a countable ambient
Hilbert basis is assumed. -/
theorem contraction_error_L2_tendsto (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (P : ℕ → Y →L[ℝ] Y) (hP : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (hconv : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y)) :
    Tendsto (fun n => ∫ x, ‖f x - P n (f x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f x - P n (f x)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [] with x
    simpa using ((tendsto_const_nhds (x := f x)).sub (hconv (f x))).norm.pow 2
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖‖f x - P n (f x)‖ ^ 2‖ ≤ 4 * ‖f x‖ ^ 2 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖f x - P n (f x)‖ ≤ 2 * ‖f x‖ :=
      (norm_sub_le _ _).trans (by linarith [hP n (f x)])
    calc
      ‖f x - P n (f x)‖ ^ 2 ≤ (2 * ‖f x‖) ^ 2 := by gcongr
      _ = 4 * ‖f x‖ ^ 2 := by ring
  simpa using tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2)
    (fun n => (hf.sub ((P n).continuous.comp_aestronglyMeasurable hf)).norm.pow 2)
    (hf2.const_mul 4) hb hlim

/-- The tail trace limit is derived from strong convergence and L2 domination. -/
theorem contraction_error_trace_tendsto (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (P : ℕ → Y →L[ℝ] Y) (hP : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (hconv : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y)) :
    Tendsto (fun n => positiveTrace basis
      (objectLedger μ (fun x => f x - P n (f x)))) atTop (𝓝 0) := by
  simp_rw [error_ledger_trace basis μ f _ hf
    ((P _).continuous.comp_aestronglyMeasurable hf) hf2 (integrable_norm_sq_clm μ f hf hf2 (P _))]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    (contraction_error_L2_tendsto μ f hf hf2 P hP hconv)

/-- A positive splitting schedule even when the error energy is exactly zero. -/
def exhaustionSplit (b : ℝ) (n : ℕ) : ℝ := Real.sqrt b + 1 / ((n : ℝ) + 1)

theorem exhaustionSplit_pos (b : ℝ) (n : ℕ) : 0 < exhaustionSplit b n := by
  unfold exhaustionSplit
  positivity

/-- Quantitative tail cost: the regularizer does not worsen b + sqrt(b). -/
theorem exhaustionSplit_tail_bound {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (1 + (exhaustionSplit b n)⁻¹) * b ≤ b + Real.sqrt b := by
  have ht := exhaustionSplit_pos b n
  have hm : b ≤ Real.sqrt b * exhaustionSplit b n := by
    dsimp [exhaustionSplit]
    rw [mul_add, ← pow_two, Real.sq_sqrt hb]
    exact le_add_of_nonneg_right (by positivity)
  have hdiv : b / exhaustionSplit b n ≤ Real.sqrt b := (div_le_iff₀ ht).mpr hm
  calc
    (1 + (exhaustionSplit b n)⁻¹) * b = b + b / exhaustionSplit b n := by ring
    _ ≤ b + Real.sqrt b := add_le_add le_rfl hdiv

theorem exhaustionSplit_tendsto_zero (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => exhaustionSplit (b n) n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [exhaustionSplit] using hb.sqrt.add hd

theorem exhaustionSplit_tail_tendsto_zero (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hlim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => (1 + (exhaustionSplit (b n) n)⁻¹) * b n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => mul_nonneg
    (add_nonneg zero_le_one (inv_nonneg.mpr (exhaustionSplit_pos (b n) n).le)) (hb n))
    (fun n => exhaustionSplit_tail_bound (hb n) n)
  simpa using hlim.add hlim.sqrt

/-- The paid ambient error operator, formed from the original response error. -/
def approximationTail (μ : Measure X) (f g : X → Y) (t : ℝ) : Y →L[ℝ] Y :=
  (1 + t⁻¹) • objectLedger μ (fun x => f x - g x)

theorem approximationTail_positive (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    (approximationTail μ f g t).IsPositive :=
  (objectLedger_positive μ _ (hf.sub hg) (integrable_norm_sq_error μ f g hf hg hf2 hg2)).smul_of_nonneg
    (c := 1 + t⁻¹) (by positivity)

/-- Exact tail trace, so an application can insert its own quantitative L2 rate. -/
theorem approximationTail_trace (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    positiveTrace basis (approximationTail μ f g t) =
      ENNReal.ofReal ((1 + t⁻¹) * ∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  rw [approximationTail, positiveTrace_smul basis _ (by positivity),
    error_ledger_trace basis μ f g hf hg hf2 hg2, ENNReal.ofReal_mul (by positivity)]

/-- Every genuine L2 approximation gives a positive ambient tail tending to zero.
Both the tail and splitting schedule are constructed from its error integrals. -/
theorem L2_approximation_exhaustion (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (g : ℕ → X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : ∀ n, Integrable (fun x => ‖g n x‖ ^ 2) μ)
    (herr : Tendsto (fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
    let t := fun n => exhaustionSplit (b n) n
    (∀ n, 0 < t n ∧ (approximationTail μ f (g n) (t n)).IsPositive ∧
      Loewner (objectLedger μ f)
        ((1 + t n) • objectLedger μ (g n) + approximationTail μ f (g n) (t n)) ∧
      positiveTrace basis (approximationTail μ f (g n) (t n)) ≤
        ENNReal.ofReal (b n + Real.sqrt (b n))) ∧
    Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n => positiveTrace basis (approximationTail μ f (g n) (t n))) atTop (𝓝 0) := by
  dsimp only
  let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
  have hb : ∀ n, 0 ≤ b n := fun n => integral_nonneg (fun x => sq_nonneg _)
  have ht := fun n => exhaustionSplit_pos (b n) n
  refine ⟨?_, exhaustionSplit_tendsto_zero b herr, ?_⟩
  · intro n
    refine ⟨ht n, approximationTail_positive μ f (g n) hf (hg n) hf2 (hg2 n) (ht n),
      approximation_ledger_bound μ f (g n) hf (hg n) hf2 (hg2 n) (ht n), ?_⟩
    rw [approximationTail_trace basis μ f (g n) hf (hg n) hf2 (hg2 n) (ht n)]
    exact ENNReal.ofReal_le_ofReal (exhaustionSplit_tail_bound (hb n) n)
  · have he (n : ℕ) : positiveTrace basis (approximationTail μ f (g n) (exhaustionSplit (b n) n)) =
        ENNReal.ofReal ((1 + (exhaustionSplit (b n) n)⁻¹) * b n) :=
      approximationTail_trace basis μ f (g n) hf (hg n) hf2 (hg2 n) (ht n)
    change Tendsto (fun n => positiveTrace basis
      (approximationTail μ f (g n) (exhaustionSplit (b n) n))) atTop (𝓝 0)
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (exhaustionSplit_tail_tendsto_zero b hb herr)

/-- Dense monotone closed subspaces construct exhaustion; a tail limit is not an input. -/
theorem projection_exhaustion (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (U : ℕ → Submodule ℝ Y) [∀ n, (U n).HasOrthogonalProjection]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure) :
    let g := fun n x => (U n).starProjection (f x)
    let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
    let t := fun n => exhaustionSplit (b n) n
    (∀ n, 0 < t n ∧ (approximationTail μ f (g n) (t n)).IsPositive ∧
      Loewner (objectLedger μ f)
        ((1 + t n) • objectLedger μ (g n) + approximationTail μ f (g n) (t n)) ∧
      positiveTrace basis (approximationTail μ f (g n) (t n)) ≤
        ENNReal.ofReal (b n + Real.sqrt (b n))) ∧
    Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n => positiveTrace basis (approximationTail μ f (g n) (t n))) atTop (𝓝 0) := by
  apply L2_approximation_exhaustion basis μ f (fun n x => (U n).starProjection (f x)) hf
    (fun n => (U n).starProjection.continuous.comp_aestronglyMeasurable hf) hf2
    (fun n => integrable_norm_sq_clm μ f hf hf2 (U n).starProjection)
  exact contraction_error_L2_tendsto μ f hf hf2 (fun n => (U n).starProjection)
    (fun n y => (U n).norm_starProjection_apply_le y)
    (fun y => Submodule.starProjection_tendsto_self U hU y hdense)

/-- The actual ledger on a closed window returns by its inclusion, with no
assumed ambient transfer identity. Finite-dimensional windows are included. -/
theorem projection_window_ledger (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (U : Submodule ℝ Y) [CompleteSpace U] :
    objectLedger μ (fun x => U.starProjection (f x)) = U.subtypeL ∘L
      objectLedger μ (fun x => U.orthogonalProjection (f x)) ∘L U.subtypeL† := by
  exact objectLedger_transport μ (fun x => U.orthogonalProjection (f x))
    (U.orthogonalProjection.continuous.comp_aestronglyMeasurable hf)
    (integrable_norm_sq_clm μ f hf hf2 U.orthogonalProjection) U.subtypeL

/-- Actual L2 approximation and local source bounds give confinement on the
original measure. The ambient mixed-term bound and tail trace are derived. -/
theorem L2_approximation_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (g : ℕ → X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : ∀ n, Integrable (fun x => ‖g n x‖ ^ 2) μ)
    (herr : Tendsto (fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x)
    (A : ℕ → Y →L[ℝ] Y) (hstage : ∀ n, Loewner (objectLedger μ (g n)) (A n))
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (htrace : ∀ n, positiveTrace basis (A n) = ENNReal.ofReal (a n))
    (halim : Tendsto a atTop (𝓝 0)) : μ {x | J x ≠ x} = 0 := by
  let b := fun n => ∫ x, ‖f x - g n x‖ ^ 2 ∂μ
  let B := fun n => objectLedger μ (fun x => f x - g n x)
  have hA (n : ℕ) : Loewner 0 (A n) := fun y =>
    (objectLedger_nonneg μ (g n) (hg n) (hg2 n) y).trans (hstage n y)
  have hB (n : ℕ) : Loewner 0 (B n) :=
    objectLedger_nonneg μ _ (hf.sub (hg n))
      (integrable_norm_sq_error μ f (g n) hf (hg n) hf2 (hg2 n))
  apply optimized_budget_confinement basis μ f J hf hf2 hsep A B hA hB a b ha
    (fun n => integral_nonneg (fun x => sq_nonneg _)) htrace
    (fun n => error_ledger_trace basis μ f (g n) hf (hg n) hf2 (hg2 n)) halim herr
  intro n t ht
  simpa only [add_sub_cancel] using split_ledger_budget μ (g n) (fun x => f x - g n x)
    (hg n) (hf.sub (hg n)) (hg2 n)
    (integrable_norm_sq_error μ f (g n) hf (hg n) hf2 (hg2 n))
    (A n) (B n) (hstage n) (fun _ => le_rfl) ht

/-- A complete constructive moving-window endpoint. Monotonicity and density
give the tail limit; local operator inequalities return by the actual inclusion.
Only the local transported source trace must still be supplied by the application. -/
theorem projection_window_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x)
    (U : ℕ → Submodule ℝ Y) [∀ n, CompleteSpace (U n)]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (B : ∀ n, U n →L[ℝ] U n)
    (hstage : ∀ n, Loewner (objectLedger μ (fun x => (U n).orthogonalProjection (f x))) (B n))
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (htrace : ∀ n, positiveTrace basis ((U n).subtypeL ∘L B n ∘L (U n).subtypeL†) =
      ENNReal.ofReal (a n)) (halim : Tendsto a atTop (𝓝 0)) : μ {x | J x ≠ x} = 0 := by
  apply L2_approximation_confinement basis μ f (fun n x => (U n).starProjection (f x)) J hf
    (fun n => (U n).starProjection.continuous.comp_aestronglyMeasurable hf) hf2
    (fun n => integrable_norm_sq_clm μ f hf hf2 (U n).starProjection)
    (contraction_error_L2_tendsto μ f hf hf2 (fun n => (U n).starProjection)
      (fun n y => (U n).norm_starProjection_apply_le y)
      (fun y => Submodule.starProjection_tendsto_self U hU y hdense))
    hsep (fun n => (U n).subtypeL ∘L B n ∘L (U n).subtypeL†) ?_ a ha htrace halim
  intro n
  rw [projection_window_ledger μ f hf hf2]
  intro y
  simpa only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left] using
    hstage n ((ContinuousLinearMap.adjoint (U n).subtypeL) y)

/-- A finite-stage quantitative bound on the original object measure. The error
contribution is its actual L2 integral, and the source/error mixed term is paid. -/
theorem approximation_quantitative_confinement (basis : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f g : X → Y)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (A : Y →L[ℝ] Y) (hstage : Loewner (objectLedger μ g) A)
    {a : ℝ} (ha : 0 ≤ a) (htrace : positiveTrace basis A = ENNReal.ofReal a)
    (s : Set X) {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hsep : ∀ x ∈ s, m ≤ ‖f x‖) :
    μ s ≤ ENNReal.ofReal (youngTrace a (∫ x, ‖f x - g x‖ ^ 2 ∂μ) t) /
      ENNReal.ofReal (m ^ 2) := by
  let B := objectLedger μ (fun x => f x - g x)
  have hB : Loewner 0 B := objectLedger_nonneg μ _ (hf.sub hg)
    (integrable_norm_sq_error μ f g hf hg hf2 hg2)
  have hA : Loewner 0 A := fun y => (objectLedger_nonneg μ g hg hg2 y).trans (hstage y)
  have hdom : Loewner (objectLedger μ f) (youngBudget A B t) := by
    simpa only [add_sub_cancel] using split_ledger_budget μ g (fun x => f x - g x)
      hg (hf.sub hg) hg2 (integrable_norm_sq_error μ f g hf hg hf2 hg2)
      A B hstage (fun _ => le_rfl) ht
  have he := youngBudget_trace_real basis A B hA hB ha
    (integral_nonneg (fun x => sq_nonneg (‖f x - g x‖))) htrace
    (error_ledger_trace basis μ f g hf hg hf2 hg2) ht
  apply (quantitative_confinement basis μ f hf hf2 s hm hsep).trans
  rw [← he]
  exact ENNReal.div_le_div_right (positiveTrace_mono basis hdom) _

end SixBirdsNeedles.MainCore
