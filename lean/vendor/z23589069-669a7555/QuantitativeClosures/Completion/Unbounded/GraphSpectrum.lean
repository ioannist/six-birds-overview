import QuantitativeClosures.Completion.Unbounded.GraphResolvent
import QuantitativeClosures.Completion.Unbounded.HeatNormGap

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual full complex graph spectrum through the earned bounded inverse
in BOTH directions; the exceptional parameter is treated separately. -/
theorem graphSpectrum_iff_resolvent_spectrum (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (z : ℂ) :
    z ∈ graphSpectrum L ↔ z ≠ -1 ∧ (1+z)⁻¹ ∈ spectrum ℂ (resolvent L hL hp) := by
  by_cases hz : z = -1
  · subst z
    simp only [graphSpectrum, Set.mem_setOf_eq, graphResolvent_neg_one L hL hp, not_true_eq_false,
      ne_eq, not_true_eq_false, false_and]
  have ha : 1+z ≠ 0 := by
    intro he
    apply hz
    calc z = (1+z)-1 := by ring
      _ = -1 := by rw [he]; simp
  have hfactor : graphResolventFactor L hL hp z =
      (1+z) • ((1+z)⁻¹ • (1 : H →L[ℂ] H) - resolvent L hL hp) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rfl
  have hunit : IsUnit (graphResolventFactor L hL hp z) ↔
      IsUnit ((1+z)⁻¹ • (1 : H →L[ℂ] H) - resolvent L hL hp) := by
    rw [hfactor]
    change IsUnit ((Units.mk0 (1+z) ha) • ((1+z)⁻¹ • (1 : H →L[ℂ] H)-resolvent L hL hp)) ↔ _
    exact isUnit_smul_iff _ _
  change (¬HasGraphResolvent L z) ↔ _
  rw [graphResolvent_iff_factor_isUnit L hL hp z, hunit]
  simpa only [hz, ne_eq, not_false_eq_true, true_and, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one]

/-- Every complex graph spectral point is an actual nonnegative real rate
from the bounded resolvent spectrum; no pure-point premise is used. -/
theorem graphSpectrum_positive_rate (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (z : ℂ) (hz : z ∈ graphSpectrum L) :
    ∃ x : ℝ, x ∈ spectrum ℝ (resolvent L hL hp) ∧ 0 < x ∧
      z = ((x⁻¹-1 : ℝ) : ℂ) ∧ 0 ≤ x⁻¹-1 := by
  obtain ⟨hzm, hw⟩ := (graphSpectrum_iff_resolvent_spectrum L hL hp z).mp hz
  obtain ⟨x, hx, he⟩ := (resolvent_selfAdjoint L hL hp).spectrumRestricts.algebraMap_image.symm ▸ hw
  have ha : 1+z ≠ 0 := by
    intro h
    apply hzm
    calc z = (1+z)-1 := by ring
      _ = -1 := by rw [h]; simp
  have hxn : x ≠ 0 := by
    intro hx0
    have he' := he
    simp only [hx0, map_zero] at he'
    exact inv_ne_zero ha he'.symm
  have hb := resolvent_spectrum_bounds (resolvent L hL hp) (resolvent_positive L hL hp)
    (resolvent_contraction L hL hp) hx
  have hxp : 0 < x := lt_of_le_of_ne hb.1 (Ne.symm hxn)
  have hez : z = ((x⁻¹-1 : ℝ) : ℂ) := by
    have heinv := congrArg (fun w : ℂ => w⁻¹) he
    simp only [inv_inv, RCLike.algebraMap_eq_ofReal] at heinv
    calc z = (1+z)-1 := by ring
      _ = (x : ℂ)⁻¹-1 := by rw [← heinv]; rfl
      _ = ((x⁻¹-1 : ℝ) : ℂ) := by simp
  have hn : 0 ≤ x⁻¹-1 := by
    have hi := one_div_le_one_div_of_le hxp hb.2
    simp only [one_div, inv_one] at hi
    exact sub_nonneg.mpr hi
  exact ⟨x, hx, hxp, hez, hn⟩

theorem real_graphSpectrum_iff (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (r : ℝ) (hr : 0 ≤ r) :
    (r : ℂ) ∈ graphSpectrum L ↔ (1+r)⁻¹ ∈ spectrum ℝ (resolvent L hL hp) := by
  rw [graphSpectrum_iff_resolvent_spectrum L hL hp]
  have hz : (r : ℂ) ≠ -1 := by
    intro h
    have he := congrArg Complex.re h
    change r = -1 at he
    linarith
  have hc : (1+(r : ℂ))⁻¹ = (((1+r)⁻¹ : ℝ) : ℂ) := by simp
  simp only [ne_eq, hz, not_false_eq_true, true_and, hc]
  simpa only [RCLike.algebraMap_eq_ofReal] using
    (spectrum.algebraMap_mem_iff ℂ (a := resolvent L hL hp) (r := (1+r)⁻¹))

/-- The original graph's real spectrum, whose positivity is derived above. -/
def realGraphSpectrum (L : H →ₗ.[ℂ] H) : Set ℝ := {r | (r : ℂ) ∈ graphSpectrum L}

/-- The least spectral RATE is attained as a spectral point, even when it
is not an eigenvalue. This establishes the actual infimum, not a surrogate. -/
theorem graphSpectrum_gap_isLeast [Nontrivial H] (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) : IsLeast (realGraphSpectrum L) (resolventGap (resolvent L hL hp)) := by
  let B := resolvent L hL hp
  have hi := resolvent_injective L hL hp
  have hb := resolvent_norm_pos B hi
  have hgap := resolventGap_nonnegative B hi (resolvent_contraction L hL hp)
  constructor
  · apply (real_graphSpectrum_iff L hL hp _ hgap).mpr
    have he : (1+resolventGap B)⁻¹ = ‖B‖ := by
      unfold resolventGap
      have hs : 1+(‖B‖⁻¹-1) = ‖B‖⁻¹ := by ring
      rw [hs, inv_inv]
    rw [he]
    exact resolvent_norm_mem_spectrum B (resolvent_positive L hL hp)
  · intro r hr
    obtain ⟨x, hx, hxp, he, _⟩ := graphSpectrum_positive_rate L hL hp (r : ℂ) hr
    have her : r = x⁻¹-1 := Complex.ofReal_injective he
    have hxb : x ≤ ‖B‖ := (Real.le_norm_self x).trans
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le B hx (resolvent_selfAdjoint L hL hp))
    have hn := one_div_le_one_div_of_le hxp hxb
    simp only [one_div] at hn
    rw [her]
    exact sub_le_sub_right hn 1

theorem graphSpectrum_gap_eq_sInf [Nontrivial H] (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) : sInf (realGraphSpectrum L) = resolventGap (resolvent L hL hp) :=
  (graphSpectrum_gap_isLeast L hL hp).csInf_eq


/-- Exact heat norm with the infimum of the actual original unbounded graph
spectrum, rather than a separately supplied spectral readout. -/
theorem original_heat_norm_spectral_gap [Nontrivial H] (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (t : ℝ≥0) :
    ‖heatOperator (resolvent L hL hp) t‖ =
      Real.exp (-(t : ℝ)*sInf (realGraphSpectrum L)) := by
  rw [graphSpectrum_gap_eq_sInf L hL hp]
  exact heatOperator_norm_gap _ (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) t

theorem original_root_energy_spectral_gap [Nontrivial H] (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (f : (positiveSquareRoot L hL hp).domain)
    (hu : ‖(f : H)‖ = 1) (delta : ℝ) (hd : 0 ≤ delta)
    (he : ‖positiveSquareRoot L hL hp f‖^2 ≤ delta) :
    sInf (realGraphSpectrum L) ≤ delta := by
  rw [graphSpectrum_gap_eq_sInf L hL hp]
  exact positiveSquareRoot_energy_gap L hL hp f hu delta hd he

/-- A genuine physical-time certificate for the constructed heat returns to
the actual unbounded spectral infimum, with the negative logarithm sign. -/
theorem original_heat_certificate_gap [Nontrivial H] (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (rho : ℝ) (hr : 0 < rho) (hc : ‖heatOperator (resolvent L hL hp) t‖ ≤ rho) :
    -Real.log rho / (t : ℝ) ≤ sInf (realGraphSpectrum L) := by
  rw [original_heat_norm_spectral_gap L hL hp t] at hc
  have he : Real.exp (-(t : ℝ)*sInf (realGraphSpectrum L)) ≤ Real.exp (Real.log rho) := by
    rwa [Real.exp_log hr]
  have hl := Real.exp_le_exp.mp he
  apply (div_le_iff₀ ht).mpr
  nlinarith

theorem original_heat_zero_certificate_impossible [Nontrivial H] (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (t : ℝ≥0) :
    ¬ ‖heatOperator (resolvent L hL hp) t‖ ≤ 0 := by
  rw [original_heat_norm_spectral_gap L hL hp t]
  exact not_le_of_gt (Real.exp_pos _)

/-- Zero carrier: every parameter has an actual bounded graph inverse,
so the graph spectrum is empty; no finite empty spectral infimum is used. -/
theorem zero_graph_resolvent [Subsingleton H] (L : H →ₗ.[ℂ] H) (z : ℂ) : HasGraphResolvent L z := by
  refine ⟨0, fun _ => by simp, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

theorem zero_graphSpectrum [Subsingleton H] (L : H →ₗ.[ℂ] H) : graphSpectrum L = ∅ := by
  ext z
  simp only [graphSpectrum, Set.mem_setOf_eq, zero_graph_resolvent L z, not_true_eq_false, Set.mem_empty_iff_false]

end QuantitativeClosures.Completion.Unbounded
