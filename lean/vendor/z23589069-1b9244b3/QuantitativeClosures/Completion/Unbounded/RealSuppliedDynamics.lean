import QuantitativeClosures.Completion.Unbounded.RealOperatorRestriction
import QuantitativeClosures.Completion.Unbounded.SuppliedDynamicsReturns

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure RealStrongSemigroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  operators : ℝ≥0 → H →L[ℝ] H
  at_zero : operators 0=1
  add_time : ∀ s t, operators (s+t)=operators s*operators t
  strong_continuity : ∀ f, Continuous (fun t => operators t f)

def RealStrongSemigroup.generatorGraph (U : RealStrongSemigroup H) : Set (H×H) :=
  {p | Tendsto (fun t : ℝ => t⁻¹ • (U.operators (Real.toNNReal t) p.1-p.1)) (𝓝[>] 0) (𝓝 p.2)}

def realNegativeGeneratorGraph (L : H →ₗ.[ℝ] H) : Set (H×H) :=
  {p | ∃ hf : p.1∈L.domain, p.2 = -L ⟨p.1,hf⟩}

/-- Genuine pair complexification of the supplied real dynamics. -/
def RealStrongSemigroup.complexify (U : RealStrongSemigroup H) : StrongSemigroup (ComplexHilbert H) where
  operators t := extendOperator (U.operators t)
  at_zero := by
    rw [U.at_zero]
    ext v
    apply complexHilbert_ext <;> rfl
  add_time s t := by
    rw [U.add_time]
    ext v
    apply complexHilbert_ext <;> rfl
  strong_continuity v :=
    (WithLp.prod_continuous_toLp 2 H H).comp
      ((U.strong_continuity (realPart v)).prodMk (U.strong_continuity (imagPart v)))

/-- Actual quotient limits in the complexification are equivalent to BOTH coordinate limits. -/
theorem real_complex_quotient_iff (U : RealStrongSemigroup H) (f v : ComplexHilbert H) :
    Tendsto (fun t : ℝ => t⁻¹ • (U.complexify.realOperator t f-f)) (𝓝[>] 0) (𝓝 v) ↔
    Tendsto (fun t : ℝ => t⁻¹ • (U.operators (Real.toNNReal t) (realPart f)-realPart f))
      (𝓝[>] 0) (𝓝 (realPart v)) ∧
    Tendsto (fun t : ℝ => t⁻¹ • (U.operators (Real.toNNReal t) (imagPart f)-imagPart f))
      (𝓝[>] 0) (𝓝 (imagPart v)) := by
  have hr : ∀ t : ℝ, realCoordinate (t⁻¹ • (U.complexify.realOperator t f-f))=
      t⁻¹ • (U.operators (Real.toNNReal t) (realPart f)-realPart f) := by
    intro t
    rw [map_smul,map_sub]
    rfl
  have hi : ∀ t : ℝ, imagCoordinate (t⁻¹ • (U.complexify.realOperator t f-f))=
      t⁻¹ • (U.operators (Real.toNNReal t) (imagPart f)-imagPart f) := by
    intro t
    rw [map_smul,map_sub]
    rfl
  constructor
  · intro hd
    constructor
    · simpa only [Function.comp_def,hr] using realCoordinate.continuous.continuousAt.tendsto.comp hd
    · simpa only [Function.comp_def,hi] using imagCoordinate.continuous.continuousAt.tendsto.comp hd
  · rintro ⟨hr',hi'⟩
    have hp := (WithLp.prod_continuous_toLp 2 H H).continuousAt.tendsto.comp (hr'.prodMk_nhds hi')
    have he : ∀ t : ℝ, t⁻¹ • (U.complexify.realOperator t f-f)=
        WithLp.toLp 2 (t⁻¹ • (U.operators (Real.toNNReal t) (realPart f)-realPart f),
          t⁻¹ • (U.operators (Real.toNNReal t) (imagPart f)-imagPart f)) := by
      intro t
      apply complexHilbert_ext
      · exact hr t
      · exact hi t
    simpa only [Function.comp_def,← he, WithLp.toLp_ofLp] using hp

/-- The input intrinsic generator graph is transported in both coordinate directions. -/
theorem real_complex_generator_graph (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L) :
    U.complexify.generatorGraph=negativeGeneratorGraph (complexGraph L) := by
  ext p
  change Tendsto (fun t : ℝ => t⁻¹ • (U.complexify.realOperator t p.1-p.1))
    (𝓝[>] 0) (𝓝 p.2) ↔ _
  rw [real_complex_quotient_iff]
  change (realPart p.1,realPart p.2)∈U.generatorGraph ∧
    (imagPart p.1,imagPart p.2)∈U.generatorGraph ↔ _
  rw [hg]
  change (∃ hr : realPart p.1∈L.domain, realPart p.2= -L ⟨realPart p.1,hr⟩) ∧
    (∃ hi : imagPart p.1∈L.domain, imagPart p.2= -L ⟨imagPart p.1,hi⟩) ↔
    ∃ hf : p.1∈(complexGraph L).domain, p.2= -complexGraph L ⟨p.1,hf⟩
  constructor
  · rintro ⟨⟨hr,hrv⟩,⟨hi,hiv⟩⟩
    refine ⟨⟨hr,hi⟩,?_⟩
    apply complexHilbert_ext
    · change realPart p.2= -L ⟨realPart p.1,hr⟩
      exact hrv
    · change imagPart p.2= -L ⟨imagPart p.1,hi⟩
      exact hiv
  · rintro ⟨hf,hv⟩
    refine ⟨⟨hf.1,?_⟩,⟨hf.2,?_⟩⟩ <;> rw [hv] <;> rfl

/-- Identification returns to the original REAL dynamics with no norm factor. -/
theorem real_supplied_dynamics_extension (U : RealStrongSemigroup H) (L : H →ₗ.[ℝ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L) (t : ℝ≥0) :
    extendOperator (U.operators t)=heatOperator
      (resolvent (complexGraph L) (complexGraph_selfAdjoint L hL) (complexGraph_positive L hp)) t :=
  supplied_semigroup_eq_heat U.complexify (complexGraph L) (complexGraph_selfAdjoint L hL)
    (complexGraph_positive L hp) (real_complex_generator_graph U L hg) t

/-- Exact physical real operator norm, measured on the original real carrier. -/
theorem real_supplied_norm_spectral_gap [Nontrivial H] (U : RealStrongSemigroup H)
    (L : H →ₗ.[ℝ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=realNegativeGeneratorGraph L) (t : ℝ≥0) :
    ‖U.operators t‖=Real.exp (-(t : ℝ)*sInf (realGraphSpectrum (complexGraph L))) := by
  haveI : Nontrivial (ComplexHilbert H) := Function.Injective.nontrivial
    (fun x y h => by simpa only [realPart_mk,realEmbed] using congrArg realPart h : Function.Injective (realEmbed (H := H)))
  rw [← extendOperator_norm, real_supplied_dynamics_extension U L hL hp hg t]
  exact original_heat_norm_spectral_gap (complexGraph L) (complexGraph_selfAdjoint L hL)
    (complexGraph_positive L hp) t

end QuantitativeClosures.Completion.Unbounded
