import QuantitativeClosures.Completion.Unbounded.RealSuppliedDynamics

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two-sided bounded inverse of the actual original REAL partial graph. -/
def RealHasGraphResolvent (L : H →ₗ.[ℝ] H) (z : ℝ) : Prop :=
  ∃ R : H →L[ℝ] H, ∃ hR : ∀ g : H, R g∈L.domain,
    (∀ g : H, L ⟨R g,hR g⟩-z • R g=g) ∧
    (∀ f : L.domain, R (L f-z • (f : H))=(f : H))

def originalRealGraphSpectrum (L : H →ₗ.[ℝ] H) : Set ℝ := {z | ¬RealHasGraphResolvent L z}

/-- Both inverse-domain directions return to the original real graph. -/
theorem realGraphResolvent_complex_iff (L : H →ₗ.[ℝ] H) (z : ℝ) :
    RealHasGraphResolvent L z ↔ HasGraphResolvent (complexGraph L) (z : ℂ) := by
  have hsr : ∀ v w : ComplexHilbert H, realPart (v-w)=realPart v-realPart w := realCoordinate.map_sub
  have hsi : ∀ v w : ComplexHilbert H, imagPart (v-w)=imagPart v-imagPart w := imagCoordinate.map_sub
  have hmr : ∀ v : ComplexHilbert H, realPart ((z : ℂ) • v)=z • realPart v := by
    intro v; simp only [realPart_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero]
  have hmi : ∀ v : ComplexHilbert H, imagPart ((z : ℂ) • v)=z • imagPart v := by
    intro v; simp only [imagPart_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,zero_add]
  constructor
  · rintro ⟨R,hR,hr,hl⟩
    refine ⟨extendOperator R, fun v => ⟨hR (realPart v),hR (imagPart v)⟩,?_,?_⟩
    · intro v
      apply complexHilbert_ext
      · simp only [hsr,hmr,complexGraph_real,realPart_extend]
        change L ⟨R (realPart v),hR (realPart v)⟩-z • R (realPart v)=realPart v
        exact hr (realPart v)
      · simp only [hsi,hmi,complexGraph_imag,imagPart_extend]
        change L ⟨R (imagPart v),hR (imagPart v)⟩-z • R (imagPart v)=imagPart v
        exact hr (imagPart v)
    · intro v
      apply complexHilbert_ext
      · simp only [realPart_extend,hsr,hmr,complexGraph_real]
        change R (L ⟨realPart v,v.property.1⟩-z • realPart v)=realPart v
        exact hl ⟨realPart v,v.property.1⟩
      · simp only [imagPart_extend,hsi,hmi,complexGraph_imag]
        change R (L ⟨imagPart v,v.property.2⟩-z • imagPart v)=imagPart v
        exact hl ⟨imagPart v,v.property.2⟩
  · rintro ⟨R,hR,hr,hl⟩
    refine ⟨realRestrictOperator R, fun g => (hR (realEmbed g)).1,?_,?_⟩
    · intro g
      have he := congrArg realPart (hr (realEmbed g))
      simp only [hsr,hmr,complexGraph_real,realEmbed,realPart_mk] at he
      change L ⟨realPart (R (realEmbed g)),(hR (realEmbed g)).1⟩-
        z • realPart (R (realEmbed g))=g at he
      exact he
    · intro f
      let v : (complexGraph L).domain := ⟨realEmbed (f : H),⟨f.property,L.domain.zero_mem⟩⟩
      have he := congrArg realPart (hl v)
      have hs : complexGraph L v-(z : ℂ) • (v : ComplexHilbert H)=realEmbed (L f-z • (f : H)) := by
        apply complexHilbert_ext
        · simp only [hsr,hmr,complexGraph_real,realEmbed,realPart_mk,v]
        · simp only [hsi,hmi,complexGraph_imag,realEmbed,imagPart_mk,v,smul_zero]
          change L (0 : L.domain)-0=0
          simp only [L.map_zero,sub_zero]
      rw [hs] at he
      exact he

/-- The actual original real spectrum agrees with the real part of the complexified graph spectrum. -/
theorem originalRealGraphSpectrum_eq (L : H →ₗ.[ℝ] H) :
    originalRealGraphSpectrum L=realGraphSpectrum (complexGraph L) := by
  ext z
  change ¬RealHasGraphResolvent L z ↔ ¬HasGraphResolvent (complexGraph L) (z : ℂ)
  rw [realGraphResolvent_complex_iff]

/-- Exact norm-gap formula with the ORIGINAL real graph spectrum. -/
theorem original_real_semigroup_norm_gap [Nontrivial H] (U : RealStrongSemigroup H)
    (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L) (t : ℝ≥0) :
    ‖U.operators t‖=Real.exp (-(t : ℝ)*sInf (originalRealGraphSpectrum L)) := by
  rw [originalRealGraphSpectrum_eq]
  exact real_supplied_norm_spectral_gap U L hL hp hg t

theorem original_real_gap_resolvent [Nontrivial H] (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) :
    sInf (originalRealGraphSpectrum L)=‖resolvent L hL hp‖⁻¹-1 := by
  haveI : Nontrivial (ComplexHilbert H) := Function.Injective.nontrivial
    (fun x y h => by simpa only [realPart_mk,realEmbed] using congrArg realPart h : Function.Injective (realEmbed (H := H)))
  rw [originalRealGraphSpectrum_eq,
    graphSpectrum_gap_eq_sInf (complexGraph L) (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)]
  unfold resolventGap
  rw [complexGraph_resolvent_norm]

/-- Zero original carrier has empty graph spectrum; no finite empty infimum is used. -/
theorem original_real_zero_spectrum [Subsingleton H] (L : H →ₗ.[ℝ] H) :
    originalRealGraphSpectrum L=∅ := by
  ext z
  change ¬RealHasGraphResolvent L z ↔ False
  simp only [iff_false,not_not]
  exact ⟨0,fun _ => by simp,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩

/-- Both physical-time certificate directions on the original real carrier. -/
theorem original_real_certificate_iff [Nontrivial H] (U : RealStrongSemigroup H)
    (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (t : ℝ≥0) (ht : 0<(t : ℝ)) (rho : ℝ) (hr : 0<rho) :
    ‖U.operators t‖≤rho ↔ -Real.log rho/(t : ℝ)≤sInf (originalRealGraphSpectrum L) := by
  rw [original_real_semigroup_norm_gap U L hL hp hg t,← Real.exp_log hr,Real.exp_le_exp]
  simp only [Real.log_exp]
  constructor
  · intro hc; apply (div_le_iff₀ ht).mpr; nlinarith
  · intro hc; have he := (div_le_iff₀ ht).mp hc; nlinarith

theorem original_real_zero_certificate_impossible [Nontrivial H] (U : RealStrongSemigroup H)
    (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L) (t : ℝ≥0) : ¬ ‖U.operators t‖≤0 := by
  rw [original_real_semigroup_norm_gap U L hL hp hg t]
  exact not_le_of_gt (Real.exp_pos _)

/-- Exact separately supplied monotone target return at the same physical time. -/
theorem original_real_physical_target [Nontrivial H] {Y : Type*} [Preorder Y]
    (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L)
    (t : ℝ≥0) (ht : 0<(t : ℝ)) (rho : ℝ) (hr : 0<rho) (hc : ‖U.operators t‖≤rho)
    (readout : ℝ → Y) (hm : Monotone readout) (actual : Y)
    (bridge : readout (sInf (originalRealGraphSpectrum L))≤actual) :
    readout (-Real.log rho/(t : ℝ))≤actual :=
  (hm ((original_real_certificate_iff U L hL hp hg t ht rho hr).mp hc)).trans bridge

end QuantitativeClosures.Completion.Unbounded
