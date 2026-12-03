import QuantitativeClosures.Completion.Unbounded.HeatContinuity

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only the structural laws of the supplied strongly continuous semigroup. -/
structure StrongSemigroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  operators : ℝ≥0 → H →L[ℂ] H
  at_zero : operators 0 = 1
  add_time : ∀ s t, operators (s+t) = operators s*operators t
  strong_continuity : ∀ f, Continuous (fun t => operators t f)

namespace StrongSemigroup

def realOperator (U : StrongSemigroup H) (t : ℝ) : H →L[ℂ] H := U.operators (Real.toNNReal t)

/-- The intrinsic generator graph is defined by actual full right-filter limits. -/
def generatorGraph (U : StrongSemigroup H) : Set (H × H) :=
  {p | Tendsto (fun t : ℝ => t⁻¹ • (U.realOperator t p.1-p.1)) (𝓝[>] 0) (𝓝 p.2)}

theorem commute (U : StrongSemigroup H) (s t : ℝ≥0) : Commute (U.operators s) (U.operators t) := by
  show U.operators s*U.operators t=U.operators t*U.operators s
  rw [← U.add_time, ← U.add_time, add_comm]

@[simp] theorem realOperator_zero (U : StrongSemigroup H) : U.realOperator 0=1 := by
  simp only [realOperator, Real.toNNReal_zero, U.at_zero]

theorem realOperator_add (U : StrongSemigroup H) {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    U.realOperator (s+t)=U.realOperator s*U.realOperator t := by
  unfold realOperator
  rw [Real.toNNReal_add hs ht, U.add_time]

end StrongSemigroup

/-- The negative original graph, with its actual domain and action. -/
def negativeGeneratorGraph (L : H →ₗ.[ℂ] H) : Set (H × H) :=
  {p | ∃ hf : p.1 ∈ L.domain, p.2 = -L ⟨p.1,hf⟩}

theorem supplied_generator_forward (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hg : U.generatorGraph = negativeGeneratorGraph L) (f : L.domain) :
    Tendsto (fun t : ℝ => t⁻¹ • (U.realOperator t f-(f : H))) (𝓝[>] 0) (𝓝 (-L f)) := by
  change ((f : H),-L f) ∈ U.generatorGraph
  rw [hg]
  exact ⟨f.property,rfl⟩

theorem supplied_generator_converse (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hg : U.generatorGraph = negativeGeneratorGraph L) (f v : H)
    (hd : Tendsto (fun t : ℝ => t⁻¹ • (U.realOperator t f-f)) (𝓝[>] 0) (𝓝 v)) :
    ∃ hf : f ∈ L.domain, L ⟨f,hf⟩ = -v := by
  have he : (f,v) ∈ U.generatorGraph := hd
  rw [hg] at he
  obtain ⟨hf,hv⟩ := he
  change v = -L ⟨f,hf⟩ at hv
  exact ⟨hf, by rw [hv, neg_neg]⟩

/-- A single fixed bounded map and the intrinsic converse earn domain preservation. -/
theorem supplied_domain_return (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hg : U.generatorGraph = negativeGeneratorGraph L) (s : ℝ≥0) (f : L.domain) :
    ∃ hf : U.operators s (f : H) ∈ L.domain,
      L ⟨U.operators s (f : H),hf⟩ = U.operators s (L f) := by
  have hl := (U.operators s).continuous.continuousAt.tendsto.comp (supplied_generator_forward U L hg f)
  have he : ∀ t : ℝ, U.operators s (t⁻¹ • (U.realOperator t f-(f : H))) =
      t⁻¹ • (U.realOperator t (U.operators s f)-U.operators s f) := by
    intro t
    have hs : U.operators s (t⁻¹ • (U.realOperator t f-(f : H))) =
        t⁻¹ • U.operators s (U.realOperator t f-(f : H)) :=
      ((U.operators s).restrictScalars ℝ).map_smul _ _
    rw [hs, map_sub]
    have hc := congrArg (fun R : H →L[ℂ] H => R (f : H)) (U.commute s (Real.toNNReal t)).eq
    change U.operators s (U.realOperator t f)=U.realOperator t (U.operators s f) at hc
    rw [hc]
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (U.realOperator t (U.operators s f)-U.operators s f))
      (𝓝[>] 0) (𝓝 (-(U.operators s (L f)))) := by
    simpa only [Function.comp_def, he, map_neg] using hl
  obtain ⟨hf,hval⟩ := supplied_generator_converse U L hg _ _ ht
  exact ⟨hf, by simpa only [neg_neg] using hval⟩

end QuantitativeClosures.Completion.Unbounded
