import QuantitativeClosuresPaper.Enlarged.Optimality
noncomputable section
namespace QuantitativeClosuresPaper2.MarkovOptimality
open QuantitativeClosuresPaper.Enlarged QuantitativeClosuresPaper.Enlarged.Completion
open QuantitativeClosures.Completion MeasureTheory
open QuantitativeClosuresPaper.Enlarged.FourState

/-- Actual kernels, not only self-adjoint operators. The restriction field binds
entries to the centered probability-L2 operator; all four Markov conditions are
on the full four-state carrier with its uniform measure and fixed lens q=x. -/
structure MarkovRealization (b : ℕ → Rates) where
  entries : ℕ → Fin 4 → Fin 4 → ℝ
  operator : ℕ → QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalL2 →L[ℝ] QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalL2
  nonnegative : ∀ j i k, 0 ≤ entries j i k
  stochastic : ∀ j i, ∑ k, entries j i k = 1
  reversible : ∀ j i k, (QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.μ {i}).toReal*entries j i k = (QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.μ {k}).toReal*entries j k i
  positive : ∀ j (f : Fin 4 → ℝ), 0 ≤ (1/4:ℝ)*∑ i, f i*(∑ k, entries j i k*f k)
  restriction : ∀ j (f : QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalL2),
    (operator j f : (Fin 4) →₂[QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.μ] ℝ) =ᵐ[QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.μ]
      fun i => ∑ k, entries j i k * f.val k
  selfAdjoint : ∀ j, IsSelfAdjoint (operator j)
  retained : ∀ j, ‖QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP*operator j*QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP‖ ≤ (b j).r
  hidden : ∀ j, ‖(1-QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP)*operator j*(1-QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP)‖ ≤ (b j).s
  leakage : ∀ j, ‖QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP*operator j*(1-QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP)‖ ≤ (b j).e

def enlargedRates (b : Budget) : Rates := ⟨b.r,b.s,b.e,b.hr,b.hs,b.he⟩

/-- One simultaneous Markov member for every enlarged-admissible sequence. -/
def actual (b : ℕ → Budget) : MarkovRealization (fun j => enlargedRates (b j)) where
  entries j := kernel (b j)
  operator j := QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalKernel (b j)
  nonnegative j := entry_nonneg (b j)
  stochastic j := row_sum (b j)
  reversible j := QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.actual_detailed_balance (b j)
  positive j f := by simpa [FourState.inner,applyKernel,div_eq_mul_inv,mul_comm] using psd (b j) f
  restriction j f := by
    rw [QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalKernel_restriction]
    have hf : QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.observable (fun i => f.val i) = f.val := Lp.ext (QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.observable_ae _)
    conv_lhs => rw [← hf]
    rw [QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.kernelL2_observable]
    exact QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.observable_ae _
  selfAdjoint j := QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalKernel_selfAdjoint (b j)
  retained j := (QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physical_block_norms (b j)).1.le
  hidden j := (QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physical_block_norms (b j)).2.1.le
  leakage j := (QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physical_block_norms (b j)).2.2.le

def Bounds (R : List Budget → ℝ) : Prop :=
  ∀ (b : ℕ → Budget) (K : MarkovRealization (fun j => enlargedRates (b j))) (n : ℕ),
    ‖compressed QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP K.operator n-retained QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP K.operator n‖ ≤
      R (List.ofFn (fun j : Fin n => b j))

theorem envelope_bounds : Bounds QuantitativeClosuresPaper.Enlarged.Optimality.listEnvelope := by
  intro b K n
  exact QuantitativeClosuresPaper.Enlarged.Optimality.envelope_bounds b K.operator ⟨K.selfAdjoint,K.retained,K.hidden,K.leakage⟩ n

/-- Quantified lower bound over actual reversible nonnegative stochastic PSD kernels. -/
theorem markov_readout_optimality (R : List Budget → ℝ) (hR : Bounds R) :
    (∀ b n, envelope b n ≤ R (List.ofFn (fun j : Fin n => b j))) ∧
    (∀ bs, QuantitativeClosuresPaper.Enlarged.Optimality.listEnvelope bs ≤ R bs) ∧
    (∀ (bs : List Budget) (n : ℕ), QuantitativeClosuresPaper.Enlarged.Optimality.listEnvelope (bs.take n) ≤ R (bs.take n)) := by
  have h : ∀ b n, envelope b n ≤ R (List.ofFn (fun j : Fin n => b j)) := by
    intro b n
    have hh := hR b (actual b) n
    change ‖compressed QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP (fun j => QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalKernel (b j)) n-
      retained QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP (fun j => QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalKernel (b j)) n‖ ≤ _ at hh
    rwa [QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physical_prefix_norm] at hh
  have hl : ∀ bs, QuantitativeClosuresPaper.Enlarged.Optimality.listEnvelope bs ≤ R bs := by
    intro bs
    simpa only [QuantitativeClosuresPaper.Enlarged.Optimality.listEnvelope,QuantitativeClosuresPaper.Enlarged.Optimality.prefix_sequence] using h (QuantitativeClosuresPaper.Enlarged.Optimality.sequence bs) bs.length
  exact ⟨h,hl,fun bs n => hl (bs.take n)⟩

theorem markov_optimal_envelope (b : ℕ → Budget) :
    (∀ j, ‖QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP*(actual b).operator j*QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP‖=(b j).r ∧
      ‖(1-QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP)*(actual b).operator j*(1-QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP)‖=(b j).s ∧
      ‖QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP*(actual b).operator j*(1-QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP)‖=(b j).e) ∧
    ProbabilityBridge b ∧
    (∀ n, ‖compressed QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP (actual b).operator n-retained QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physicalP (actual b).operator n‖ = envelope b n) ∧
    (∀ (R : List Budget → ℝ), Bounds R → ∀ bs, QuantitativeClosuresPaper.Enlarged.Optimality.listEnvelope bs ≤ R bs) := by
  exact ⟨fun j => QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physical_block_norms (b j), probability_bridge b,
    QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability.physical_prefix_norm b, fun R hR => (markov_readout_optimality R hR).2.1⟩
end QuantitativeClosuresPaper2.MarkovOptimality
