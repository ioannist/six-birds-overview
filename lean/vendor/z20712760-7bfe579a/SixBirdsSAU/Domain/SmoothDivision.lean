import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SixBirdsSAU.Domain.SmoothDivision
open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- Compact parameter integration preserves a continuous sequence of actual derivatives. -/
theorem hasDerivAt_compact_integral
    (H : ℕ → ℝ → ℝ → ℝ)
    (continuous : ∀ n, Continuous (H n).uncurry)
    (derivatives : ∀ n t s, HasDerivAt (fun u => H n u s) (H (n + 1) t s) t)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in Icc (0 : ℝ) 1, H n u s)
      (∫ s in Icc (0 : ℝ) 1, H (n + 1) t s) t := by
  have compact := isCompact_Icc (a := t - 1) (b := t + 1)
  obtain ⟨B, bound⟩ := (compact.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image
    (continuous (n + 1)).norm.continuousOn
  have sectionContinuous (m : ℕ) (u : ℝ) : Continuous (H m u) :=
    (continuous m).comp (continuous_const.prodMk continuous_id)
  have boundAE : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ∀ u ∈ Ioo (t - 1) (t + 1), ‖H (n + 1) u s‖ ≤ B := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall (fun s hs u hu =>
      bound (mem_image_of_mem (fun z : ℝ × ℝ => ‖H (n + 1) z.1 z.2‖)
        (show (u, s) ∈ Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) 1 from
          ⟨⟨hu.1.le, hu.2.le⟩, hs⟩)))
  have integrableBound : Integrable (fun _ : ℝ => B) (volume.restrict (Icc (0 : ℝ) 1)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall (fun u => (sectionContinuous n u).aestronglyMeasurable))
    ((sectionContinuous n t).continuousOn.integrableOn_Icc)
    (sectionContinuous (n + 1) t).aestronglyMeasurable
    boundAE integrableBound
    (Eventually.of_forall (fun s u _ => derivatives n u s))).2

theorem contDiff_compact_integral
    (H : ℕ → ℝ → ℝ → ℝ)
    (continuous : ∀ n, Continuous (H n).uncurry)
    (derivatives : ∀ n t s, HasDerivAt (fun u => H n u s) (H (n + 1) t s) t) :
    ContDiff ℝ ∞ (fun t => ∫ s in Icc (0 : ℝ) 1, H 0 t s) := by
  have iterated (n : ℕ) :
      iteratedDeriv n (fun t => ∫ s in Icc (0 : ℝ) 1, H 0 t s) =
        (fun t => ∫ s in Icc (0 : ℝ) 1, H n t s) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext (fun t => (hasDerivAt_compact_integral H continuous derivatives n t).deriv)
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iterated]
  exact fun t => (hasDerivAt_compact_integral H continuous derivatives n t).differentiableAt

/-- The Hadamard divided difference is genuinely smooth, including at its base point. -/
theorem contDiff_dslope {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    ContDiff ℝ ∞ (dslope f x) := by
  let H : ℕ → ℝ → ℝ → ℝ :=
    fun n t s => s ^ n * iteratedDeriv (n + 1) f (x + s * (t - x))
  have continuous (n : ℕ) : Continuous (H n).uncurry := by
    have h := hf.continuous_iteratedDeriv (n + 1)
      (WithTop.coe_le_coe.mpr (le_top : (n + 1 : ℕ∞) ≤ ⊤))
    exact (continuous_snd.pow n).mul (h.comp
      (continuous_const.add (continuous_snd.mul (continuous_fst.sub continuous_const))))
  have derivatives (n : ℕ) (t s : ℝ) :
      HasDerivAt (fun u => H n u s) (H (n + 1) t s) t := by
    have inner : HasDerivAt (fun u : ℝ => x + s * (u - x)) s t := by
      simpa using (((hasDerivAt_id t).sub_const x).const_mul s).const_add x
    have outer := (hf.differentiable_iteratedDeriv (n + 1)
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top (n + 1)))
      (x + s * (t - x))).hasDerivAt
    have result := (outer.comp t inner).const_mul (s ^ n)
    convert result using 1
    dsimp [H]
    rw [← iteratedDeriv_succ]
    ring
  have smooth := contDiff_compact_integral H continuous derivatives
  have integralIdentity (t : ℝ) :
      (∫ s in Icc (0 : ℝ) 1, H 0 t s) = dslope f x t := by
    by_cases same : t = x
    · subst t
      dsimp [H]
      simp [iteratedDeriv_succ, dslope_same, integral_const]
    · have pathDerivative (s : ℝ) :
          HasDerivAt (fun r => f (x + r * (t - x)))
            ((t - x) * deriv f (x + s * (t - x))) s := by
        have inner : HasDerivAt (fun r : ℝ => x + r * (t - x)) (t - x) s := by
          simpa using ((hasDerivAt_id s).mul_const (t - x)).const_add x
        simpa only [mul_comm] using (hf.differentiable (by simp) _).hasDerivAt.comp s inner
      have pathContinuous : Continuous (fun s : ℝ => (t - x) * deriv f (x + s * (t - x))) :=
        continuous_const.mul ((hf.continuous_deriv (by simp)).comp
          (continuous_const.add (continuous_id.mul continuous_const)))
      have formula := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => pathDerivative s) (pathContinuous.intervalIntegrable 0 1)
      have multiplied : (t - x) * (∫ s in Icc (0 : ℝ) 1, H 0 t s) = f t - f x := by
        rw [← integral_const_mul]
        dsimp [H]
        simp only [pow_zero, one_mul, iteratedDeriv_succ, iteratedDeriv_zero]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        simpa using formula
      apply (mul_left_cancel₀ (sub_ne_zero.mpr same))
      exact multiplied.trans (sub_smul_dslope f x t).symm
  rw [← funext integralIdentity]
  exact smooth

/-- A cutoff supplies a globally smooth representative of every local smooth germ. -/
theorem exists_global_smooth_representative {x : ℝ} {f : ℝ → ℝ} {U : Set ℝ}
    (neighbourhood : U ∈ 𝓝 x) (smooth : ContDiffOn ℝ ∞ f U) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, positive, contained⟩ := Metric.mem_nhds_iff.mp neighbourhood
  let bump : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t => bump t * f t
  have globallySmooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases inside : t ∈ Metric.ball x r
    · have neighbourhoodAt : U ∈ 𝓝 t := mem_of_superset (Metric.isOpen_ball.mem_nhds inside) contained
      exact bump.contDiffAt.mul ((smooth t (contained inside)).contDiffAt neighbourhoodAt)
    · have outside : t ∈ (Metric.closedBall x (r / 2))ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball, not_lt] at inside ⊢
        linarith
      have zeroNearby : g =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds outside] with u hu
        have hdist : r / 2 ≤ dist u x := by
          have := hu
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at this
          exact this.le
        dsimp [g]
        rw [bump.zero_of_le_dist hdist, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq zeroNearby
  refine ⟨g, globallySmooth, ?_⟩
  filter_upwards [bump.eventuallyEq_one] with t ht
  change bump t * f t = f t
  rw [ht]
  exact one_mul _

theorem dslope_eventuallyEq {f g : ℝ → ℝ} {x : ℝ} (equal : f =ᶠ[𝓝 x] g) :
    dslope f x =ᶠ[𝓝 x] dslope g x := by
  have valueEq := equal.self_of_nhds
  have derivativeEq := equal.deriv_eq
  filter_upwards [equal] with t ht
  by_cases same : t = x
  · subst t
    simpa only [dslope_same] using derivativeEq
  · simp only [dslope_of_ne _ same, slope_def_field, ht, valueEq]

end SixBirdsSAU.Domain.SmoothDivision
