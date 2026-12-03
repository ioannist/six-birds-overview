import QuantitativeClosures.Completion.Unbounded.ClosedRealCalculus
import QuantitativeClosures.Completion.Unbounded.ComplexGraph

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The inherited real action agrees with complex restriction, coordinate by coordinate. -/
theorem complexHilbert_real_action (r : ℝ) (v : ComplexHilbert H) : (r : ℂ) • v=r • v := by
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r v).symm

def realCoordinateLinear : ComplexHilbert H →ₗ[ℝ] H where
  toFun := realPart
  map_add' := realPart_add
  map_smul' r v := by
    rw [← complexHilbert_real_action]
    simp only [realPart_smul,imagPart_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero,zero_add,RingHom.id_apply]

def imagCoordinateLinear : ComplexHilbert H →ₗ[ℝ] H where
  toFun := imagPart
  map_add' := imagPart_add
  map_smul' r v := by
    rw [← complexHilbert_real_action]
    simp only [realPart_smul,imagPart_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero,zero_add,RingHom.id_apply]

theorem realCoordinate_bound (v : ComplexHilbert H) : ‖realPart v‖≤‖v‖ := by
  have he := complexHilbert_norm_sq v
  nlinarith [sq_nonneg ‖imagPart v‖, norm_nonneg v, norm_nonneg (realPart v)]

theorem imagCoordinate_bound (v : ComplexHilbert H) : ‖imagPart v‖≤‖v‖ := by
  have he := complexHilbert_norm_sq v
  nlinarith [sq_nonneg ‖realPart v‖, norm_nonneg v, norm_nonneg (imagPart v)]

def realCoordinate : ComplexHilbert H →L[ℝ] H :=
  realCoordinateLinear.mkContinuous 1 (fun v => by simpa using realCoordinate_bound v)
def imagCoordinate : ComplexHilbert H →L[ℝ] H :=
  imagCoordinateLinear.mkContinuous 1 (fun v => by simpa using imagCoordinate_bound v)

def realEmbedding : H →ₗᵢ[ℝ] ComplexHilbert H where
  toFun := realEmbed
  map_add' x y := by
    apply complexHilbert_ext <;> simp only [realEmbed,realPart_add,imagPart_add,realPart_mk,imagPart_mk,add_zero]
  map_smul' r x := by
    rw [← complexHilbert_real_action]
    apply complexHilbert_ext <;> simp only [realEmbed,realPart_smul,imagPart_smul,realPart_mk,imagPart_mk,Complex.ofReal_re,Complex.ofReal_im,zero_smul,smul_zero,sub_zero,zero_add,RingHom.id_apply]
  norm_map' := realEmbed_norm

/-- The actual original image is the closed kernel of the bounded imaginary coordinate. -/
def originalRealCarrier : Submodule ℝ (ComplexHilbert H) := imagCoordinate.ker

theorem originalRealCarrier_closed : IsClosed (originalRealCarrier (H := H) : Set (ComplexHilbert H)) :=
  imagCoordinate.isClosed_ker

theorem originalRealCarrier_iff (v : ComplexHilbert H) :
    v∈originalRealCarrier ↔ ∃ x : H, v=realEmbed x := by
  change imagPart v=0 ↔ _
  constructor
  · intro hv
    exact ⟨realPart v, complexHilbert_ext rfl (by simpa [realEmbed] using hv)⟩
  · rintro ⟨x,rfl⟩
    simp [realEmbed]

theorem realEmbed_mem_carrier (x : H) : realEmbed x∈originalRealCarrier :=
  (originalRealCarrier_iff _).mpr ⟨x,rfl⟩

theorem extendOperator_preserves_carrier (T : H →L[ℝ] H) :
    ∀ v∈originalRealCarrier, extendOperator T v∈originalRealCarrier := by
  intro v hv
  obtain ⟨x,rfl⟩ := (originalRealCarrier_iff v).mp hv
  rw [extendOperator_real]
  exact realEmbed_mem_carrier _

/-- Actual original resolvent extension has all real continuous-CFC returns. -/
theorem real_resolvent_cfc_carrier (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (u : C(spectrum ℝ (extendOperator (resolvent L hL hp)),ℝ)) (x : H) :
    (cfcHom (extendOperator_selfAdjoint _ (resolvent_selfAdjoint L hL hp))) u (realEmbed x)
      ∈originalRealCarrier :=
  continuous_cfc_preserves_real_carrier _ _ originalRealCarrier originalRealCarrier_closed
    (extendOperator_preserves_carrier _) u _ (realEmbed_mem_carrier x)

/-- Every legal real scalar L2 input preserves the original closed real Hilbert image. -/
theorem real_resolvent_scalar_carrier (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (x : H)
    (v : Lp ℝ 2 (boundedVectorMeasure (extendOperator (resolvent L hL hp))
      (extendOperator_selfAdjoint _ (resolvent_selfAdjoint L hL hp)) (realEmbed x))) :
    scalarVectorExtension (extendOperator (resolvent L hL hp))
      (extendOperator_selfAdjoint _ (resolvent_selfAdjoint L hL hp)) (realEmbed x) v
      ∈originalRealCarrier :=
  scalar_extension_preserves_real_carrier _ _ originalRealCarrier originalRealCarrier_closed
    (extendOperator_preserves_carrier _) _ (realEmbed_mem_carrier x) v

end QuantitativeClosures.Completion.Unbounded
