import SixBirdsNeedles.MainCore.Douglas
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Positive object ledgers constructed as Bochner integrals of rank-one operators.
The measure and response are genuine, not finite-weight surrogates. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsNeedles.MainCore
open XiCore InnerProductSpace
variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The actual positive object ledger of a response. -/
def objectLedger (μ : Measure X) (f : X → Y) : Y →L[ℝ] Y :=
  ∫ x, rankOne ℝ (f x) (f x) ∂μ

omit [CompleteSpace Y] in
/-- Square-integrable strongly measurable readouts give an integrable operator field. -/
theorem integrable_rankOne (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    Integrable (fun x => rankOne ℝ (f x) (f x)) μ := by
  have hc : Continuous (fun y : Y => rankOne ℝ y y) :=
    (rankOne ℝ).continuous.clm_apply continuous_id
  apply hL2.mono' (hc.comp_aestronglyMeasurable hf)
  filter_upwards [] with x
  simp [pow_two]

omit [CompleteSpace Y] in
/-- The L2 condition is exactly Bochner integrability of the positive rank-one field. -/
theorem integrable_rankOne_iff (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) :
    Integrable (fun x => rankOne ℝ (f x) (f x)) μ ↔
      Integrable (fun x => ‖f x‖ ^ 2) μ := by
  constructor
  · intro h
    simpa only [norm_rankOne, ← pow_two] using h.norm
  · exact integrable_rankOne μ f hf

/-- Each quadratic readout of the operator is the integral of a squared scalar response. -/
theorem objectLedger_quadratic (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (y : Y) :
    ⟪y, objectLedger μ f y⟫_ℝ = ∫ x, ⟪y, f x⟫_ℝ ^ 2 ∂μ := by
  have hr := integrable_rankOne μ f hf hL2
  have he : Integrable (fun x => rankOne ℝ (f x) (f x) y) μ :=
    (ContinuousLinearMap.apply ℝ Y y).integrable_comp hr
  rw [objectLedger, ContinuousLinearMap.integral_apply hr, ← integral_inner (𝕜 := ℝ) he y]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [rankOne_apply, inner_smul_right, real_inner_comm, pow_two]

/-- Bilinear readouts commute with the Bochner integral. -/
theorem objectLedger_inner (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (y z : Y) :
    ⟪y, objectLedger μ f z⟫_ℝ = ∫ x, ⟪y, f x⟫_ℝ * ⟪z, f x⟫_ℝ ∂μ := by
  have hr := integrable_rankOne μ f hf hL2
  have he : Integrable (fun x => rankOne ℝ (f x) (f x) z) μ :=
    (ContinuousLinearMap.apply ℝ Y z).integrable_comp hr
  rw [objectLedger, ContinuousLinearMap.integral_apply hr, ← integral_inner (𝕜 := ℝ) he y]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [rankOne_apply, inner_smul_right, real_inner_comm, mul_comm]

/-- The constructed positive ledger is symmetric, not merely quadratically nonnegative. -/
theorem objectLedger_symmetric (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    (objectLedger μ f).IsSymmetric := by
  intro y z
  change ⟪objectLedger μ f y, z⟫_ℝ = ⟪y, objectLedger μ f z⟫_ℝ
  rw [real_inner_comm z (objectLedger μ f y)]
  simp only [objectLedger_inner μ f hf hL2]
  congr 1
  ext x
  exact mul_comm _ _

/-- The constructed ledger has nonnegative quadratic forms. -/
theorem objectLedger_nonneg (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    Loewner 0 (objectLedger μ f) := by
  intro y
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero, RCLike.re_to_real]
  rw [objectLedger_quadratic μ f hf hL2]
  exact integral_nonneg (fun x => sq_nonneg (⟪y, f x⟫_ℝ))

/-- Positivity, including the symmetric part required over the real field, is constructed. -/
theorem objectLedger_positive (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    (objectLedger μ f).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨objectLedger_symmetric μ f hf hL2, ?_⟩
  intro y
  simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero, RCLike.re_to_real,
    real_inner_comm y] using objectLedger_nonneg μ f hf hL2 y

omit [CompleteSpace Y] in
/-- Scalar coordinate energies are integrable; this is derived from the operator integral. -/
theorem integrable_coordinate_square (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (y : Y) :
    Integrable (fun x => ⟪y, f x⟫_ℝ ^ 2) μ := by
  have hr := integrable_rankOne μ f hf hL2
  have he : Integrable (fun x => rankOne ℝ (f x) (f x) y) μ :=
    (ContinuousLinearMap.apply ℝ Y y).integrable_comp hr
  have h := Integrable.const_inner (𝕜 := ℝ) y he
  simpa only [rankOne_apply, inner_smul_right, real_inner_comm y, pow_two] using h

/-- Positive trace in an orthonormal basis, valued in ENNReal so divergence is not hidden. -/
def positiveTrace {ι : Type*} (b : HilbertBasis ι ℝ Y) (A : Y →L[ℝ] Y) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ⟪b i, A (b i)⟫_ℝ

omit [CompleteSpace Y] in
/-- Parseval, expressed in the positive extended reals used for trace and Tonelli. -/
theorem parseval_ennreal {ι : Type*} (b : HilbertBasis ι ℝ Y) (y : Y) :
    (∑' i, ENNReal.ofReal (⟪b i, y⟫_ℝ ^ 2)) = ENNReal.ofReal (‖y‖ ^ 2) := by
  have hs : Summable (fun i => ⟪b i, y⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm y, pow_two] using b.summable_inner_mul_inner y y
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs]
  congr 1
  simpa only [real_inner_comm y, pow_two, real_inner_self_eq_norm_sq] using
    b.tsum_inner_mul_inner y y

omit [CompleteSpace Y] in
/-- A separable set of responses uses only countably many coordinates of any Hilbert basis. -/
theorem separable_coordinate_support {ι : Type*} (b : HilbertBasis ι ℝ Y)
    {t : Set Y} (ht : TopologicalSpace.IsSeparable t) :
    ∃ I : Set ι, I.Countable ∧ ∀ y ∈ t, ∀ i ∉ I, ⟪b i, y⟫_ℝ = 0 := by
  classical
  obtain ⟨d, hd, htd⟩ := ht
  letI : Countable d := hd.to_subtype
  have hc (y : Y) : (Function.support (fun i => ⟪b i, y⟫_ℝ)).Countable := by
    convert (b.summable_inner_mul_inner y y).countable_support using 1
    ext i
    simp [Function.mem_support, real_inner_comm y]
  let I : Set ι := ⋃ y : d, Function.support (fun i => ⟪b i, (y : Y)⟫_ℝ)
  refine ⟨I, Set.countable_iUnion (fun y => hc y), ?_⟩
  intro y hy i hi
  have hd0 : d ⊆ {z | ⟪b i, z⟫_ℝ = 0} := by
    intro z hz
    by_contra hne
    exact hi (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hne⟩)
  exact closure_minimal hd0 (isClosed_eq (by fun_prop) continuous_const) (htd hy)

/-- Tonelli proves the trace identity on a countable Hilbert basis, including infinite rank. -/
theorem objectLedger_trace_countable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  simp only [positiveTrace, objectLedger_quadratic μ f hf hL2]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (integrable_coordinate_square μ f hf hL2 _)
    (Eventually.of_forall fun x => sq_nonneg _)]
  rw [← lintegral_tsum (fun i =>
    (integrable_coordinate_square μ f hf hL2 (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  simp_rw [parseval_ennreal]

/-- The trace identity on an arbitrary Hilbert space. Strong measurability supplies a
common countable coordinate support, so the use of Tonelli does not assume ambient separability. -/
theorem objectLedger_trace {ι : Type*} (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  classical
  obtain ⟨t, ht, hft⟩ := hf.isSeparable_ae_range
  obtain ⟨I, hI, hzero⟩ := separable_coordinate_support b ht
  letI : Countable I := hI.to_subtype
  have hsupport : Function.support
      (fun i => ENNReal.ofReal ⟪b i, objectLedger μ f (b i)⟫_ℝ) ⊆ I := by
    intro i hi
    by_contra hin
    apply hi
    dsimp only
    rw [objectLedger_quadratic μ f hf hL2]
    have hz : (∫ x, ⟪b i, f x⟫_ℝ ^ 2 ∂μ) = 0 := by
      calc
        _ = ∫ _x : X, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hft] with x hx
          simp [hzero (f x) hx i hin]
        _ = 0 := integral_zero _ _
    simp [hz]
  unfold positiveTrace
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  simp only [objectLedger_quadratic μ f hf hL2]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (integrable_coordinate_square μ f hf hL2 _)
    (Eventually.of_forall fun x => sq_nonneg _)]
  rw [← lintegral_tsum (fun i : I =>
    (integrable_coordinate_square μ f hf hL2 (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [hft] with x hx
  have hs : Function.support (fun i => ENNReal.ofReal (⟪b i, f x⟫_ℝ ^ 2)) ⊆ I := by
    intro i hi
    by_contra hin
    apply hi
    simp [hzero (f x) hx i hin]
  rw [tsum_subtype_eq_of_support_subset hs]
  exact parseval_ennreal b (f x)

/-- The constructed ledger's positive trace is independent of the chosen Hilbert basis. -/
theorem objectLedger_trace_basis_independent {ι κ : Type*}
    (b : HilbertBasis ι ℝ Y) (c : HilbertBasis κ ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = positiveTrace c (objectLedger μ f) := by
  rw [objectLedger_trace b μ f hf hL2, objectLedger_trace c μ f hf hL2]

/-- Square integrability proves finiteness of the positive trace. -/
theorem objectLedger_trace_ne_top {ι : Type*} (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) ≠ ⊤ := by
  rw [objectLedger_trace b μ f hf hL2,
    ← ofReal_integral_eq_lintegral_ofReal hL2 (Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- In finite dimension, the positive trace agrees with Mathlib's ordinary operator trace. -/
theorem positiveTrace_eq_finite_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Y) (A : Y →L[ℝ] Y) (hA : Loewner 0 A) :
    positiveTrace b.toHilbertBasis A = ENNReal.ofReal (LinearMap.trace ℝ Y A.toLinearMap) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b, positiveTrace, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · simp only [OrthonormalBasis.coe_toHilbertBasis, ContinuousLinearMap.coe_coe]
  · intro i _
    simpa using hA (b i)

/-- The usual real-valued trace identity for finite response spaces. -/
theorem objectLedger_trace_finite {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Y) (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    LinearMap.trace ℝ Y (objectLedger μ f).toLinearMap = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ b]
  change (∑ i, ⟪b i, objectLedger μ f (b i)⟫_ℝ) = _
  simp_rw [objectLedger_quadratic μ f hf hL2]
  rw [← integral_finset_sum Finset.univ (fun i _ => integrable_coordinate_square μ f hf hL2 (b i))]
  apply integral_congr_ae
  filter_upwards [] with x
  simpa only [real_inner_comm (f x), pow_two, real_inner_self_eq_norm_sq] using
    b.sum_inner_mul_inner (f x) (f x)

/-- Ledger collapse detects the readout even in a nonseparable ambient Hilbert space.
Strong measurability supplies an essentially separable range; no countable ambient basis is assumed. -/
theorem objectLedger_zero_iff_general (μ : Measure X) (f : X → Y)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    objectLedger μ f = 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  constructor
  · intro hz
    have hi (y : Y) : ∀ᵐ x ∂μ, ⟪y, f x⟫_ℝ = 0 := by
      have hq : (∫ x, ⟪y, f x⟫_ℝ ^ 2 ∂μ) = 0 := by
        rw [← objectLedger_quadratic μ f hf hL2 y, hz]
        simp
      have he := (integral_eq_zero_iff_of_nonneg
        (fun x => sq_nonneg (⟪y, f x⟫_ℝ)) (integrable_coordinate_square μ f hf hL2 y)).mp hq
      simpa only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff] using he
    obtain ⟨t, ht, hft⟩ := hf.isSeparable_ae_range
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht _ hft
    intro c
    simpa only [InnerProductSpace.toDual_symm_apply, Filter.EventuallyEq, Pi.zero_apply] using
      hi ((InnerProductSpace.toDual ℝ Y).symm c)
  · intro h
    unfold objectLedger
    calc
      (∫ x, rankOne ℝ (f x) (f x) ∂μ) = ∫ _x : X, (0 : Y →L[ℝ] Y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        exact rankOne_eq_zero.mpr (Or.inl hx)
      _ = 0 := integral_zero _ _

end SixBirdsNeedles.MainCore
