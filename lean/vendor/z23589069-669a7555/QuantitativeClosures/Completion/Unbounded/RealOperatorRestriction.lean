import QuantitativeClosures.Completion.Unbounded.RealHilbertCarrier
import QuantitativeClosures.Completion.Unbounded.RealBorelProperties
import QuantitativeClosures.Completion.Unbounded.RateProjectionReturn

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Restriction uses the actual bounded coordinate maps and isometric original embedding. -/
def realRestrictOperator (R : ComplexHilbert H →L[ℂ] ComplexHilbert H) : H →L[ℝ] H :=
  realCoordinate.comp ((R.restrictScalars ℝ).comp realEmbedding.toContinuousLinearMap)

theorem realRestrictOperator_embed (R : ComplexHilbert H →L[ℂ] ComplexHilbert H)
    (hR : ∀ v∈originalRealCarrier, R v∈originalRealCarrier) (x : H) :
    R (realEmbed x)=realEmbed (realRestrictOperator R x) := by
  have hc := hR (realEmbed x) (realEmbed_mem_carrier x)
  change imagPart (R (realEmbed x))=0 at hc
  apply complexHilbert_ext
  · rfl
  · simpa only [imagPart_mk, realEmbed] using hc

theorem complexHilbert_decomposition (v : ComplexHilbert H) :
    v=realEmbed (realPart v)+(Complex.I : ℂ) • realEmbed (imagPart v) := by
  apply complexHilbert_ext <;>
    simp only [realPart_add,imagPart_add,realPart_smul,imagPart_smul,realEmbed,
      realPart_mk,imagPart_mk,Complex.I_re,Complex.I_im,one_smul,zero_smul,sub_zero,zero_add,add_zero]

/-- Complex vector linearity earns extension equality, hence exact operator norm. -/
theorem realRestrictOperator_extension (R : ComplexHilbert H →L[ℂ] ComplexHilbert H)
    (hR : ∀ v∈originalRealCarrier, R v∈originalRealCarrier) :
    extendOperator (realRestrictOperator R)=R := by
  ext v
  rw [complexHilbert_decomposition v]
  simp only [map_add,map_smul,extendOperator_real,← realRestrictOperator_embed R hR]

theorem realRestrictOperator_norm (R : ComplexHilbert H →L[ℂ] ComplexHilbert H)
    (hR : ∀ v∈originalRealCarrier, R v∈originalRealCarrier) : ‖realRestrictOperator R‖=‖R‖ := by
  rw [← extendOperator_norm, realRestrictOperator_extension R hR]

/-- A real bounded Borel function preserves the actual original real carrier. -/
theorem realBorelOperator_carrier (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (u : spectrum ℝ (extendOperator T) → ℝ) (hu : Measurable u)
    (M : ℝ) (hM : 0≤M) (hb : ∀ x, ‖u x‖≤M) :
    ∀ v∈originalRealCarrier,
      realBorelOperator (extendOperator T) (extendOperator_selfAdjoint T hT) u hu M hM hb v∈originalRealCarrier := by
  intro v hv
  change scalarVectorValue _ _ v u _∈originalRealCarrier
  exact scalar_value_preserves_real_carrier _ _ originalRealCarrier originalRealCarrier_closed
    (extendOperator_preserves_carrier T) v hv u _

/-- The restricted Borel operator has exactly the complexified operator norm, including H=0. -/
theorem realBorelOperator_restriction_norm (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (u : spectrum ℝ (extendOperator T) → ℝ) (hu : Measurable u)
    (M : ℝ) (hM : 0≤M) (hb : ∀ x, ‖u x‖≤M) :
    ‖realRestrictOperator (realBorelOperator (extendOperator T)
      (extendOperator_selfAdjoint T hT) u hu M hM hb)‖=
    ‖realBorelOperator (extendOperator T) (extendOperator_selfAdjoint T hT) u hu M hM hb‖ :=
  realRestrictOperator_norm _ (realBorelOperator_carrier T hT u hu M hM hb)

end QuantitativeClosures.Completion.Unbounded
