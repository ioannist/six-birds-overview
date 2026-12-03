import QuantitativeClosures.Completion.Unbounded.SemigroupCalculus

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Halving uses the actual self-adjoint semigroup, not a pure-point spectral
argument. -/
theorem heatOperator_half_zero (B : H →L[ℂ] H) (hp : B.IsPositive)
    (hn : ‖B‖ ≤ 1) (t : ℝ≥0) (f : H) (hz : heatOperator B t f = 0) :
    heatOperator B (t / 2) f = 0 := by
  have hs : IsSelfAdjoint (heatOperator B (t/2)) := (heatOperator_positive B (t/2)).isSelfAdjoint
  have he := (heatOperator B (t/2)).apply_norm_sq_eq_inner_adjoint_right f
  have hadj : (heatOperator B (t/2)).adjoint = heatOperator B (t/2) := hs.star_eq
  rw [hadj] at he
  change ‖heatOperator B (t/2) f‖^2 = (inner ℂ f (heatOperator B (t/2) (heatOperator B (t/2) f))).re at he
  have hm : heatOperator B (t/2) * heatOperator B (t/2) = heatOperator B t := by
    rw [← heatOperator_mul B hp hn]
    congr 1
    ring
  have hv := congrArg (fun T : H →L[ℂ] H => T f) hm
  change heatOperator B (t/2) (heatOperator B (t/2) f) = heatOperator B t f at hv
  rw [hv, hz] at he
  simp only [inner_zero_right, Complex.zero_re] at he
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (heatOperator B (t/2) f)])

/-- The constructed heat semigroup is injective at every finite time, on an
arbitrary complete Hilbert space, using dyadic halving and strong continuity. -/
theorem heatOperator_injective (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (t : ℝ≥0) :
    Function.Injective (heatOperator B t) := by
  suffices hkernel : ∀ f : H, heatOperator B t f = 0 → f = 0 by
    intro f g hfg
    apply sub_eq_zero.mp
    apply hkernel
    simp only [map_sub, hfg, sub_self]
  intro f hz
  have hall : ∀ n : ℕ, heatOperator B (t * (1/2 : ℝ≥0)^n) f = 0 := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have hh := heatOperator_half_zero B hp hn (t * (1/2 : ℝ≥0)^n) f ih
      convert hh using 1
      congr 1
      rw [pow_succ]
      ring
  have ht : Tendsto (fun n : ℕ => t * (1/2 : ℝ≥0)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 1/2)
      (by norm_num : (1/2 : ℝ≥0) < 1)).const_mul t
  have hf := (heatOperator_strong_zero B hi hp hn f).comp ht
  have hzero : Tendsto (fun n : ℕ => heatOperator B (t*(1/2 : ℝ≥0)^n) f) atTop (𝓝 0) := by
    simpa only [hall] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
  exact tendsto_nhds_unique hf hzero

/-- A zero norm certificate is impossible on a nonzero carrier. -/
theorem heatOperator_norm_pos [Nontrivial H] (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (t : ℝ≥0) : 0 < ‖heatOperator B t‖ := by
  apply norm_pos_iff.mpr
  intro hz
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  apply hf
  apply heatOperator_injective B hi hp hn t
  simp [hz]

end QuantitativeClosures.Completion.Unbounded
