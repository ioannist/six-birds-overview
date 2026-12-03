import QuantitativeClosures.Completion.Unbounded.RealBorelOperator
import QuantitativeClosures.Completion.Unbounded.ScalarL2Multiplier
import QuantitativeClosures.Completion.Unbounded.ContinuousMeasureWeight

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous weighting is derived separately by RMK uniqueness. The common
measure here earns the simultaneous scalar L2 limits used in multiplication. -/
theorem realBorelValue_continuous_product (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M)
    (f : H) (u : C(spectrum ℝ B, ℝ)) :
    realBorelValue B hB h hm M hb ((cfcHom hB) u f) =
      scalarVectorExtension B hB f
        (scalarL2Multiplier (boundedVectorMeasure B hB f) u u.continuous.measurable
          ‖u‖ (norm_nonneg u) (fun x => u.norm_coe_le_norm x)
          ((boundedBorel_memLp B hB f h hm M hb).toLp h)) := by
  let w := (cfcHom hB) u f
  let ν := boundedVectorMeasure B hB f + boundedVectorMeasure B hB w
  have hf : boundedVectorMeasure B hB f ≤ ν := Measure.le_add_right (le_refl _)
  have hw : boundedVectorMeasure B hB w ≤ ν := Measure.le_add_left (le_refl _)
  have hall : ∀ v : Lp ℝ 2 ν,
      scalarVectorExtension B hB w (scalarL2Restriction _ ν hw v) =
        scalarVectorExtension B hB f
          (scalarL2Multiplier (boundedVectorMeasure B hB f) u u.continuous.measurable
            ‖u‖ (norm_nonneg u) (fun x => u.norm_coe_le_norm x)
            (scalarL2Restriction _ ν hf v)) := by
    intro v
    exact (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun k => by
        rw [scalarVectorExtension_restrict_continuous, scalarL2Restriction_continuous,
          scalarL2Multiplier_continuous]
        change (cfcHom hB) k w = scalarVectorExtension B hB f (continuousScalarMap B hB f (u*k))
        rw [scalarVectorExtension_continuous, mul_comm u k, map_mul]
        rfl)
  have hh : MemLp h 2 ν := MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hb)
  have he := hall (hh.toLp h)
  rw [scalarL2Restriction_toLp _ ν hw h hh (boundedBorel_memLp B hB w h hm M hb),
    scalarL2Restriction_toLp _ ν hf h hh (boundedBorel_memLp B hB f h hm M hb)] at he
  exact he

/-- The two pointwise multiplication orders agree on the actual quotient,
using its a.e. representatives. -/
theorem scalarL2Multiplier_comm_continuous (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (u : C(spectrum ℝ B, ℝ)) :
    scalarL2Multiplier (boundedVectorMeasure B hB f) u u.continuous.measurable
      ‖u‖ (norm_nonneg u) (fun x => u.norm_coe_le_norm x)
      ((boundedBorel_memLp B hB f h hm M hb).toLp h) =
    scalarL2Multiplier (boundedVectorMeasure B hB f) h hm M hM hb
      (continuousScalarMap B hB f u) := by
  let μ := boundedVectorMeasure B hB f
  let hh := boundedBorel_memLp B hB f h hm M hb
  change (scalarL2Product_memLp μ u u.continuous.measurable ‖u‖
    (fun x => u.norm_coe_le_norm x) (hh.toLp h)).toLp _ =
    (scalarL2Product_memLp μ h hm M hb (continuousScalarMap B hB f u)).toLp _
  apply Lp.ext
  filter_upwards [(scalarL2Product_memLp μ u u.continuous.measurable ‖u‖
      (fun x => u.norm_coe_le_norm x) (hh.toLp h)).coeFn_toLp,
    (scalarL2Product_memLp μ h hm M hb (continuousScalarMap B hB f u)).coeFn_toLp,
    hh.coeFn_toLp, u.coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with x hl hr hhx hux
  rw [hl, hr, hhx]
  change u x*h x = h x*ContinuousMap.toLp 2 μ ℝ u x
  rw [hux, mul_comm]

/-- The fixed Borel operator acts continuously on every scalar L2 vector.
Its fixed bound controls the varying-vector limit; continuous approximants
need no uniform sup bound. -/
theorem realBorelOperator_scalar_intertwine (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (f : H) (v : Lp ℝ 2 (boundedVectorMeasure B hB f)) :
    realBorelOperator B hB h hm M hM hb (scalarVectorExtension B hB f v) =
      scalarVectorExtension B hB f
        (scalarL2Multiplier (boundedVectorMeasure B hB f) h hm M hM hb v) := by
  exact (continuousScalarMap_dense B hB f).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => by
      rw [scalarVectorExtension_continuous]
      change realBorelValue B hB h hm M hb ((cfcHom hB) u f) = _
      rw [realBorelValue_continuous_product, scalarL2Multiplier_comm_continuous])

theorem boundedRealProduct_bound {X : Type*} (h k : X → ℝ) (M N : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (hk : ∀ x, ‖k x‖ ≤ N) : ∀ x, ‖h x*k x‖ ≤ M*N := by
  intro x
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hk x) hM)

/-- Actual multiplication of bounded Borel operators on the original H. -/
theorem realBorelOperator_mul (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h k : spectrum ℝ B → ℝ) (hm : Measurable h) (km : Measurable k)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hb : ∀ x, ‖h x‖ ≤ M) (hk : ∀ x, ‖k x‖ ≤ N) :
    realBorelOperator B hB h hm M hM hb * realBorelOperator B hB k km N hN hk =
      realBorelOperator B hB (fun x => h x*k x) (hm.mul km) (M*N) (mul_nonneg hM hN)
        (boundedRealProduct_bound h k M N hM hb hk) := by
  ext f
  change realBorelOperator B hB h hm M hM hb
    (scalarVectorExtension B hB f ((boundedBorel_memLp B hB f k km N hk).toLp k)) = _
  rw [realBorelOperator_scalar_intertwine]
  rw [scalarL2Multiplier_toLp _ h hm M hM hb k (boundedBorel_memLp B hB f k km N hk)
    (boundedBorel_memLp B hB f (fun x => h x*k x) (hm.mul km) (M*N)
      (boundedRealProduct_bound h k M N hM hb hk))]
  rfl

end QuantitativeClosures.Completion.Unbounded
