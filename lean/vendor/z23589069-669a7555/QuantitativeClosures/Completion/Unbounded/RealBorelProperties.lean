import QuantitativeClosures.Completion.Unbounded.RealBorelOperator
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Earned scalar L2 isometry, including the zero measure. -/
def scalarVectorIsometry (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    Lp ℝ 2 (boundedVectorMeasure B hB f) →ₗᵢ[ℝ] H where
  toLinearMap := (scalarVectorExtension B hB f).toLinearMap
  norm_map' := scalarVectorExtension_norm B hB f

theorem scalarVectorValue_diagonal (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (h : spectrum ℝ B → ℝ) (hh : MemLp h 2 (boundedVectorMeasure B hB f)) :
    (inner ℂ f (scalarVectorValue B hB f h hh)).re = ∫ x, h x ∂boundedVectorMeasure B hB f := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let oneMap : C(spectrum ℝ B, ℝ) := 1
  have hone : scalarVectorIsometry B hB f (continuousScalarMap B hB f oneMap) = f := by
    change scalarVectorExtension B hB f (continuousScalarMap B hB f oneMap) = f
    rw [scalarVectorExtension_continuous]
    simp only [oneMap, map_one, ContinuousLinearMap.one_apply]
  have he := (scalarVectorIsometry B hB f).inner_map_map
    (continuousScalarMap B hB f oneMap) (hh.toLp h)
  rw [hone, real_inner_eq_re_inner ℂ] at he
  change (inner ℂ f (scalarVectorValue B hB f h hh)).re =
    inner ℝ (continuousScalarMap B hB f oneMap) (hh.toLp h) at he
  rw [he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (boundedVectorMeasure B hB f), hh.coeFn_toLp] with x hx hy
  change inner ℝ (ContinuousMap.toLp 2 (boundedVectorMeasure B hB f) ℝ oneMap x) (hh.toLp h x) = h x
  rw [hx, hy]
  change h x * 1 = h x
  exact mul_one _

theorem realBorelOperator_inner (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (f g : H) :
    inner ℂ g (realBorelOperator B hB h hm M hM hb f) =
      inner ℂ (realBorelOperator B hB h hm M hM hb g) f := by
  let ν := boundedVectorMeasure B hB f + boundedVectorMeasure B hB g
  have hf : boundedVectorMeasure B hB f ≤ ν := Measure.le_add_right (le_refl _)
  have hg : boundedVectorMeasure B hB g ≤ ν := Measure.le_add_left (le_refl _)
  have hall : ∀ v : Lp ℝ 2 ν,
      inner ℂ g (scalarVectorExtension B hB f (scalarL2Restriction _ ν hf v)) =
        inner ℂ (scalarVectorExtension B hB g (scalarL2Restriction _ ν hg v)) f := by
    intro v
    exact (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop))
      (fun u => by
        rw [scalarVectorExtension_restrict_continuous, scalarVectorExtension_restrict_continuous]
        have hs : IsSelfAdjoint ((cfcHom hB) u) := cfcHom_predicate hB u
        exact (hs.isSymmetric g f).symm)
  have hh : MemLp h 2 ν := MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hb)
  have he := hall (hh.toLp h)
  rw [scalarL2Restriction_toLp _ ν hf h hh (boundedBorel_memLp B hB f h hm M hb),
    scalarL2Restriction_toLp _ ν hg h hh (boundedBorel_memLp B hB g h hm M hb)] at he
  exact he

theorem realBorelOperator_selfAdjoint (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) : IsSelfAdjoint (realBorelOperator B hB h hm M hM hb) := by
  apply (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr
  intro f g
  exact (realBorelOperator_inner B hB h hm M hM hb g f).symm

/-- The actual Borel diagonal integral is earned from scalar L2 inner
products. Integrability is explicit, independently of totalized integrals. -/
theorem realBorelOperator_diagonal (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (f : H) :
    Integrable h (boundedVectorMeasure B hB f) ∧
    (inner ℂ f (realBorelOperator B hB h hm M hM hb f)).re = ∫ x, h x ∂boundedVectorMeasure B hB f := by
  refine ⟨MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    (boundedBorel_memLp B hB f h hm M hb), ?_⟩
  exact scalarVectorValue_diagonal B hB f h (boundedBorel_memLp B hB f h hm M hb)

end QuantitativeClosures.Completion.Unbounded
