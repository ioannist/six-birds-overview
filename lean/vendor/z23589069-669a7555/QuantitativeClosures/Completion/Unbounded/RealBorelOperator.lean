import QuantitativeClosures.Completion.Unbounded.ScalarL2Extension
import QuantitativeClosures.Completion.Unbounded.ScalarL2Restriction

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded real Borel function evaluated through the earned scalar L2
completion, on each original vector. -/
def realBorelValue (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M) (f : H) : H :=
  scalarVectorValue B hB f h (boundedBorel_memLp B hB f h hm M hb)

theorem scalarVectorExtension_restrict_continuous (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (ν : Measure (spectrum ℝ B)) [IsFiniteMeasure ν]
    (hle : boundedVectorMeasure B hB f ≤ ν) (u : C(spectrum ℝ B, ℝ)) :
    scalarVectorExtension B hB f
      (scalarL2Restriction (boundedVectorMeasure B hB f) ν hle (ContinuousMap.toLp 2 ν ℝ u)) =
      (cfcHom hB) u f := by
  rw [scalarL2Restriction_continuous]
  exact scalarVectorExtension_continuous B hB f u

/-- Common-measure completion earns vector additivity, before any Borel
operator linearity is used. -/
theorem realBorelValue_add (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M) (f g : H) :
    realBorelValue B hB h hm M hb (f+g) =
      realBorelValue B hB h hm M hb f + realBorelValue B hB h hm M hb g := by
  let ν := boundedVectorMeasure B hB f + boundedVectorMeasure B hB g + boundedVectorMeasure B hB (f+g)
  have hf : boundedVectorMeasure B hB f ≤ ν :=
    Measure.le_add_right (Measure.le_add_right (le_refl _))
  have hg : boundedVectorMeasure B hB g ≤ ν :=
    Measure.le_add_right (Measure.le_add_left (le_refl _))
  have hfg : boundedVectorMeasure B hB (f+g) ≤ ν := Measure.le_add_left (le_refl _)
  have hall : ∀ v : Lp ℝ 2 ν,
      scalarVectorExtension B hB (f+g) (scalarL2Restriction _ ν hfg v) =
        scalarVectorExtension B hB f (scalarL2Restriction _ ν hf v) +
        scalarVectorExtension B hB g (scalarL2Restriction _ ν hg v) := by
    intro v
    exact (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop))
      (fun u => by simp only [scalarVectorExtension_restrict_continuous, map_add])
  have hh : MemLp h 2 ν := MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hb)
  have he := hall (hh.toLp h)
  rw [scalarL2Restriction_toLp _ ν hfg h hh (boundedBorel_memLp B hB (f+g) h hm M hb),
    scalarL2Restriction_toLp _ ν hf h hh (boundedBorel_memLp B hB f h hm M hb),
    scalarL2Restriction_toLp _ ν hg h hh (boundedBorel_memLp B hB g h hm M hb)] at he
  exact he

/-- Complex homogeneity in the original vector is earned separately from
real linearity in the scalar L2 argument. -/
theorem realBorelValue_smul (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M) (a : ℂ) (f : H) :
    realBorelValue B hB h hm M hb (a • f) = a • realBorelValue B hB h hm M hb f := by
  let ν := boundedVectorMeasure B hB f + boundedVectorMeasure B hB (a • f)
  have hf : boundedVectorMeasure B hB f ≤ ν := Measure.le_add_right (le_refl _)
  have haf : boundedVectorMeasure B hB (a • f) ≤ ν := Measure.le_add_left (le_refl _)
  have hall : ∀ v : Lp ℝ 2 ν,
      scalarVectorExtension B hB (a • f) (scalarL2Restriction _ ν haf v) =
        a • scalarVectorExtension B hB f (scalarL2Restriction _ ν hf v) := by
    intro v
    exact (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop))
      (fun u => by simp only [scalarVectorExtension_restrict_continuous, map_smul])
  have hh : MemLp h 2 ν := MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hb)
  have he := hall (hh.toLp h)
  rw [scalarL2Restriction_toLp _ ν haf h hh (boundedBorel_memLp B hB (a • f) h hm M hb),
    scalarL2Restriction_toLp _ ν hf h hh (boundedBorel_memLp B hB f h hm M hb)] at he
  exact he

theorem realBorelValue_bound (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (f : H) :
    ‖realBorelValue B hB h hm M hb f‖ ≤ M*‖f‖ := by
  have hi := (boundedBorel_memLp B hB f h hm M hb).integrable_sq
  have he := scalarVectorValue_norm_sq B hB f h (boundedBorel_memLp B hB f h hm M hb)
  have hb2 : ∀ x, (h x)^2 ≤ M^2 := by
    intro x
    have hx := hb x
    rw [Real.norm_eq_abs, abs_le] at hx
    nlinarith [sq_nonneg (h x), sq_nonneg M]
  have hbound := integral_mono hi (integrable_const (M^2)) hb2
  rw [integral_const, smul_eq_mul, boundedVectorMeasure_mass] at hbound
  change ‖realBorelValue B hB h hm M hb f‖^2 = _ at he
  nlinarith [norm_nonneg (realBorelValue B hB h hm M hb f), norm_nonneg f,
    mul_nonneg hM (norm_nonneg f)]

/-- Actual bounded complex-linear operator from a bounded real Borel
function; vector linearity and its norm bound have been derived above. -/
def realBorelOperator (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := realBorelValue B hB h hm M hb
      map_add' := realBorelValue_add B hB h hm M hb
      map_smul' := fun a f => by simpa only [RingHom.id_apply] using realBorelValue_smul B hB h hm M hb a f }
    M (realBorelValue_bound B hB h hm M hM hb)

theorem realBorelOperator_norm_sq (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (f : H) :
    ‖realBorelOperator B hB h hm M hM hb f‖^2 = ∫ x, (h x)^2 ∂boundedVectorMeasure B hB f :=
  scalarVectorValue_norm_sq B hB f h (boundedBorel_memLp B hB f h hm M hb)

end QuantitativeClosures.Completion.Unbounded
