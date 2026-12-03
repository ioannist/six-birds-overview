import QuantitativeClosures.Completion.Unbounded.ContinuousVectorCalculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real continuous functional calculus evaluated on the original vector. -/
def continuousVectorMap (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    C(spectrum ℝ B, ℝ) →ₗ[ℝ] H where
  toFun h := (cfcHom hB) h f
  map_add' h k := by simp only [map_add, ContinuousLinearMap.add_apply]
  map_smul' r h := by simp only [map_smul, ContinuousLinearMap.smul_apply, RingHom.id_apply]

/-- The scalar L2 quotient map uses the actual finite RMK measure. -/
def continuousScalarMap (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    C(spectrum ℝ B, ℝ) →ₗ[ℝ] Lp ℝ 2 (boundedVectorMeasure B hB f) :=
  (ContinuousMap.toLp 2 (boundedVectorMeasure B hB f) ℝ).toLinearMap

theorem continuousScalarMap_dense (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    DenseRange (continuousScalarMap B hB f) :=
  ContinuousMap.toLp_denseRange ℝ (boundedVectorMeasure B hB f) ℝ (p := 2) (by norm_num)

theorem continuousScalarMap_norm_sq (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : C(spectrum ℝ B, ℝ)) :
    ‖continuousScalarMap B hB f h‖^2 = ∫ x, (h x)^2 ∂boundedVectorMeasure B hB f := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
  change inner ℝ (ContinuousMap.toLp 2 (boundedVectorMeasure B hB f) ℝ h)
    (ContinuousMap.toLp 2 (boundedVectorMeasure B hB f) ℝ h) = _
  rw [ContinuousMap.inner_toLp]
  simp only [RCLike.conj_to_real, ← pow_two]

theorem continuousVectorMap_norm (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : C(spectrum ℝ B, ℝ)) :
    ‖continuousVectorMap B hB f h‖ = ‖continuousScalarMap B hB f h‖ := by
  have hv := continuous_vector_norm_identity B hB f h
  have hs := continuousScalarMap_norm_sq B hB f h
  change ‖continuousVectorMap B hB f h‖^2 = _ at hv
  nlinarith [norm_nonneg (continuousVectorMap B hB f h),
    norm_nonneg (continuousScalarMap B hB f h)]

/-- Completion through the scalar quotient; the proved relative norm bound
excludes the native extension's fallback branch. -/
def scalarVectorExtension (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    Lp ℝ 2 (boundedVectorMeasure B hB f) →L[ℝ] H :=
  (continuousVectorMap B hB f).extendOfNorm (continuousScalarMap B hB f)

theorem scalarVectorExtension_continuous (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : C(spectrum ℝ B, ℝ)) :
    scalarVectorExtension B hB f (continuousScalarMap B hB f h) = (cfcHom hB) h f := by
  exact LinearMap.extendOfNorm_eq (continuousScalarMap_dense B hB f)
    ⟨1, fun u => by simpa only [one_mul, continuousVectorMap_norm] using le_refl ‖continuousScalarMap B hB f u‖⟩ h

theorem scalarVectorExtension_norm (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (v : Lp ℝ 2 (boundedVectorMeasure B hB f)) :
    ‖scalarVectorExtension B hB f v‖ = ‖v‖ := by
  have hr : ∀ w ∈ Set.range (continuousScalarMap B hB f),
      ‖scalarVectorExtension B hB f w‖ = ‖w‖ := by
    intro w hw
    rcases hw with ⟨h, rfl⟩
    rw [scalarVectorExtension_continuous]
    exact continuousVectorMap_norm B hB f h
  exact (continuousScalarMap_dense B hB f).induction hr
    (isClosed_eq (by fun_prop) (by fun_prop)) v

theorem scalarVectorExtension_opNorm_le (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    ‖scalarVectorExtension B hB f‖ ≤ 1 := by
  exact LinearMap.opNorm_extendOfNorm_le (continuousScalarMap_dense B hB f)
    (by norm_num) (fun u => by simpa only [one_mul, continuousVectorMap_norm] using le_refl ‖continuousScalarMap B hB f u‖)

/-- The L2 quotient representative has the exact scalar square integral. -/
theorem scalar_toLp_norm_sq (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f)) :
    ‖hh.toLp h‖^2 = ∫ x, (h x)^2 ∂boundedVectorMeasure B hB f := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
  change inner ℝ (hh.toLp h) (hh.toLp h) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Evaluation of a genuine scalar L2 function in the original Hilbert space. -/
def scalarVectorValue (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (h : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f)) : H :=
  scalarVectorExtension B hB f (hh.toLp h)

theorem scalarVectorValue_norm_sq (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f)) :
    ‖scalarVectorValue B hB f h hh‖^2 = ∫ x, (h x)^2 ∂boundedVectorMeasure B hB f := by
  rw [scalarVectorValue, scalarVectorExtension_norm, scalar_toLp_norm_sq]

theorem scalarVectorValue_add (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (h k : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f))
    (hk : MemLp k 2 (boundedVectorMeasure B hB f)) :
    scalarVectorValue B hB f (h+k) (hh.add hk) =
      scalarVectorValue B hB f h hh + scalarVectorValue B hB f k hk := by
  unfold scalarVectorValue
  rw [MemLp.toLp_add hh hk, map_add]

theorem scalarVectorValue_difference_norm (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h k : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f))
    (hk : MemLp k 2 (boundedVectorMeasure B hB f)) :
    ‖scalarVectorValue B hB f h hh - scalarVectorValue B hB f k hk‖^2 =
      ∫ x, (h x-k x)^2 ∂boundedVectorMeasure B hB f := by
  have he := scalarVectorValue_norm_sq B hB f (h-k) (hh.sub hk)
  unfold scalarVectorValue at he ⊢
  rw [MemLp.toLp_sub hh hk, map_sub] at he
  exact he

/-- All scalar-L2 continuous approximation limits give the constructed value. -/
theorem scalarVectorValue_limit {ι : Type*} (l : Filter ι)
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (h : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f))
    (u : ι → C(spectrum ℝ B, ℝ))
    (hu : Filter.Tendsto (fun i => continuousScalarMap B hB f (u i)) l (nhds (hh.toLp h))) :
    Filter.Tendsto (fun i => (cfcHom hB) (u i) f) l
      (nhds (scalarVectorValue B hB f h hh)) := by
  simpa only [Function.comp_def, scalarVectorExtension_continuous, scalarVectorValue] using
    (scalarVectorExtension B hB f).continuous.continuousAt.tendsto.comp hu

/-- Measurability and the actual pointwise bound earn scalar L2 membership. -/
theorem boundedBorel_memLp (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M) :
    MemLp h 2 (boundedVectorMeasure B hB f) :=
  MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hb)

end QuantitativeClosures.Completion.Unbounded
