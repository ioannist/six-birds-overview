import QuantitativeClosures.Completion.Unbounded.OriginalGeneratorDerivative

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem heatReal_commute (B : H →L[ℂ] H) (t : ℝ) : Commute (heatReal B t) B := by
  unfold heatReal heatOperator
  split
  · exact Commute.one_left B
  · exact (Commute.refl B).cfc_real _

/-- An arbitrary vector with an actual strong derivative lies in the original graph domain. -/
theorem original_generator_right_derivative_converse (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f h : H)
    (hd : Tendsto (fun t : ℝ => t⁻¹ • (heatReal (resolvent L hL hp) t f-f))
      (𝓝[>] 0) (𝓝 (-h))) : ∃ hf : f ∈ L.domain, L ⟨f,hf⟩ = h := by
  let B := resolvent L hL hp
  let bf : L.domain := ⟨B f, resolvent_domain L hL hp f⟩
  have hb := B.continuous.continuousAt.tendsto.comp hd
  have hc : ∀ t : ℝ, B (t⁻¹ • (heatReal B t f-f)) = t⁻¹ • (heatReal B t (B f)-B f) := by
    intro t
    have hs : B (t⁻¹ • (heatReal B t f-f)) = t⁻¹ • B (heatReal B t f-f) :=
      (B.restrictScalars ℝ).map_smul _ _
    rw [hs, map_sub]
    have he := congrArg (fun R : H →L[ℂ] H => R f) (heatReal_commute B t).eq
    change heatReal B t (B f) = B (heatReal B t f) at he
    rw [he]
  have hb' : Tendsto (fun t : ℝ => t⁻¹ • (heatReal B t (B f)-B f)) (𝓝[>] 0) (𝓝 (-B h)) := by
    change Tendsto (fun t : ℝ => B (t⁻¹ • (heatReal B t f-f))) (𝓝[>] 0) (𝓝 (B (-h))) at hb
    simpa only [hc, map_neg] using hb
  have hf' := original_generator_right_derivative L hL hp bf
  have hh : B h = f-B f := by
    have he := tendsto_nhds_unique hb' hf'
    rw [resolvent_generator L hL hp f] at he
    exact neg_injective he
  have hpre : B (f+h) = f := by rw [map_add, hh]; abel
  have hdom : f ∈ L.domain := hpre ▸ resolvent_domain L hL hp (f+h)
  refine ⟨hdom, ?_⟩
  have hs : (⟨f,hdom⟩ : L.domain) = ⟨B (f+h), resolvent_domain L hL hp (f+h)⟩ := Subtype.ext hpre.symm
  rw [hs, resolvent_generator L hL hp, hpre]
  abel

/-- Exact derivative graph identification, with no supplied domain or value identity. -/
theorem original_generator_right_derivative_iff (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f h : H) :
    Tendsto (fun t : ℝ => t⁻¹ • (heatReal (resolvent L hL hp) t f-f))
      (𝓝[>] 0) (𝓝 (-h)) ↔ ∃ hf : f ∈ L.domain, L ⟨f,hf⟩ = h := by
  constructor
  · exact original_generator_right_derivative_converse L hL hp f h
  · rintro ⟨hf, rfl⟩
    exact original_generator_right_derivative L hL hp ⟨f,hf⟩

end QuantitativeClosures.Completion.Unbounded
