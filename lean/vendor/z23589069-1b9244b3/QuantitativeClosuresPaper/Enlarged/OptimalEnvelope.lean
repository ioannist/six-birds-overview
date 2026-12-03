import QuantitativeClosuresPaper.Enlarged.FourStateProbability

namespace QuantitativeClosuresPaper.Enlarged.Completion
noncomputable section
open QuantitativeClosures.Completion
open FourState MeasureTheory
open scoped ENNReal

/-- The admissible Markov budgets are included in the larger nonnegative class. -/
def ofBudget (b : Budget) : Rates := ⟨b.r,b.s,b.e,b.hr,b.hs,b.he⟩

theorem comparisonProduct_budget (b : ℕ → Budget) (n : ℕ) :
    comparisonProduct (fun j => ofBudget (b j)) n = matrixProduct b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change comparison (ofBudget (b n))*comparisonProduct (fun j => ofBudget (b j)) n =
      M (b n)*matrixProduct b n
    rw [ih]
    rfl

def envelope (b : ℕ → Budget) (n : ℕ) : ℝ :=
  matrixProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r

theorem envelope_nonnegative (b : ℕ → Budget) (n : ℕ) : 0 ≤ envelope b n := by
  simpa only [envelope,FourState.matrix_column,← FourState.R_product] using FourState.envelope_nonneg b n

/-- Universal analytic half, with no finite-dimensional or stochastic restriction on E. -/
theorem universal_upper {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (K : Submodule 𝕜 E) [CompleteSpace K]
    (b : ℕ → Budget) (T : ℕ → E →L[𝕜] E) (hT : ∀ j, IsSelfAdjoint (T j))
    (hr : ∀ j, ‖K.starProjection*T j*K.starProjection‖ ≤ (b j).r)
    (hs : ∀ j, ‖(1-K.starProjection)*T j*(1-K.starProjection)‖ ≤ (b j).s)
    (he : ∀ j, ‖K.starProjection*T j*(1-K.starProjection)‖ ≤ (b j).e) (n : ℕ) :
    ‖compressed K.starProjection T n-retained K.starProjection T n‖ ≤ envelope b n := by
  have h := hilbert_envelope K T hT (fun j => ofBudget (b j)) hr hs he n
  rw [comparisonProduct_budget] at h
  exact h

/-- Raw actual-realization properties, not assumptions or fields supplied to a realizer.
The probability, lens and centered Hilbert space are fixed for the entire sequence. -/
def RealizerProperties (b : ℕ → Budget) : Prop :=
  (∀ i : Fin 4, FourStateProbability.μ {i} = (1/4 : ℝ≥0∞)) ∧
  (∀ f : Vec, lensExpectation f =ᵐ[FourStateProbability.μ]
    MeasureTheory.condExp FourStateProbability.lensAlgebra FourStateProbability.μ f) ∧
  (∀ j i k, 0 ≤ kernel (b j) i k) ∧
  (∀ j i, ∑ k, kernel (b j) i k = 1) ∧
  (∀ j i k, (FourStateProbability.μ {i}).toReal * kernel (b j) i k =
    (FourStateProbability.μ {k}).toReal * kernel (b j) k i) ∧
  (∀ j k, ∑ i, (1/4:ℝ)*kernel (b j) i k = 1/4) ∧
  (∀ j, IsSelfAdjoint (FourStateHilbert.centeredKernel (b j))) ∧
  (∀ j (a : FourStateHilbert.centered),
    0 ≤ Inner.inner ℝ a (FourStateHilbert.centeredKernel (b j) a)) ∧
  (∀ j, ‖FourStateHilbert.centeredP*FourStateHilbert.centeredKernel (b j)*FourStateHilbert.centeredP‖ = (b j).r) ∧
  (∀ j, ‖(1-FourStateHilbert.centeredP)*FourStateHilbert.centeredKernel (b j)*(1-FourStateHilbert.centeredP)‖ = (b j).s) ∧
  (∀ j, ‖FourStateHilbert.centeredP*FourStateHilbert.centeredKernel (b j)*(1-FourStateHilbert.centeredP)‖ = (b j).e)

theorem realizer_properties (b : ℕ → Budget) : RealizerProperties b := by
  refine ⟨FourStateProbability.atom_weight,FourStateProbability.expectation_condExp,
    fun j => entry_nonneg (b j),fun j => row_sum (b j),
    fun j => FourStateProbability.actual_detailed_balance (b j),
    fun j => uniform_invariant (b j),
    fun j => FourStateHilbert.centered_kernel_selfAdjoint (b j),
    fun j => FourStateHilbert.centered_kernel_psd (b j),
    fun j => FourStateHilbert.centered_retained_norm (b j),?_,?_⟩
  · intro j
    rw [← FourStateHilbert.centered_complement]
    exact FourStateHilbert.centered_hidden_norm (b j)
  · intro j
    rw [← FourStateHilbert.centered_complement]
    exact FourStateHilbert.centered_leakage_norm (b j)


/-- Original probability-domain bridge for the constructed member, derived on the
actual mean-zero L² subspace with its conditional-expectation projection. -/
def ProbabilityBridge (b : ℕ → Budget) : Prop :=
  FourStateProbability.lensAlgebra = MeasurableSpace.comap q (borel ℝ) ∧
  FourStateProbability.physicalP = FourStateProbability.physicalP.range.starProjection ∧
  (∀ f : (Fin 4) →₂[FourStateProbability.μ] ℝ,
    f ∈ FourStateProbability.physicalL2 ↔ ∫ i, f i ∂FourStateProbability.μ = 0) ∧
  (∀ j (f : FourStateProbability.physicalL2),
    (FourStateProbability.physicalKernel (b j) f : (Fin 4) →₂[FourStateProbability.μ] ℝ) =
      FourStateProbability.kernelL2 (b j) f.val) ∧
  (∀ f : FourStateProbability.physicalL2,
    (FourStateProbability.physicalP f : (Fin 4) →₂[FourStateProbability.μ] ℝ) =ᵐ[FourStateProbability.μ]
      MeasureTheory.condExp FourStateProbability.lensAlgebra FourStateProbability.μ (fun i => f.val i)) ∧
  (∀ j, IsSelfAdjoint (FourStateProbability.kernelL2 (b j))) ∧
  (∀ j (f : (Fin 4) →₂[FourStateProbability.μ] ℝ),
    0 ≤ Inner.inner ℝ f (FourStateProbability.kernelL2 (b j) f)) ∧
  (∀ j, ‖FourStateProbability.physicalP*FourStateProbability.physicalKernel (b j)*FourStateProbability.physicalP‖ = (b j).r ∧
    ‖(1-FourStateProbability.physicalP)*FourStateProbability.physicalKernel (b j)*(1-FourStateProbability.physicalP)‖ = (b j).s ∧
    ‖FourStateProbability.physicalP*FourStateProbability.physicalKernel (b j)*(1-FourStateProbability.physicalP)‖ = (b j).e) ∧
  (∀ j, IsSelfAdjoint (FourStateProbability.physicalKernel (b j))) ∧
  (∀ j (f : FourStateProbability.physicalL2), 0 ≤ Inner.inner ℝ f (FourStateProbability.physicalKernel (b j) f)) ∧
  (∀ j (f : (Fin 4) →₂[FourStateProbability.μ] ℝ),
    (∀ᵐ i ∂FourStateProbability.μ, 0 ≤ f i) → ∀ᵐ i ∂FourStateProbability.μ, 0 ≤ FourStateProbability.kernelL2 (b j) f i) ∧
  (∀ j, FourStateProbability.kernelL2 (b j) (FourStateProbability.observable one) = FourStateProbability.observable one) ∧
  (∀ j (f : (Fin 4) →₂[FourStateProbability.μ] ℝ),
    ∫ i, FourStateProbability.kernelL2 (b j) f i ∂FourStateProbability.μ = ∫ i, f i ∂FourStateProbability.μ)

theorem probability_bridge (b : ℕ → Budget) : ProbabilityBridge b :=
  ⟨FourStateProbability.lensAlgebra_eq_q,FourStateProbability.physical_projection_actual,
    FourStateProbability.centeredEmbedding_range,
    fun j => FourStateProbability.physicalKernel_restriction (b j),
    FourStateProbability.physicalP_condExp,
    fun j => FourStateProbability.actual_kernel_selfAdjoint (b j),
    fun j => FourStateProbability.actual_kernel_psd (b j),
    fun j => FourStateProbability.physical_block_norms (b j),
    fun j => FourStateProbability.physicalKernel_selfAdjoint (b j),
    fun j => FourStateProbability.physicalKernel_psd (b j),
    fun j => FourStateProbability.kernelL2_positive (b j),
    fun j => FourStateProbability.kernelL2_constants (b j),
    fun j => FourStateProbability.kernelL2_invariant (b j)⟩


/-- The constructed probability member actually instantiates the universal Hilbert theorem. -/
theorem realizer_upper (b : ℕ → Budget) (n : ℕ) :
    ‖compressed FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n -
      retained FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n‖ ≤ envelope b n := by
  have h := universal_upper FourStateProbability.physicalP.range b
    (fun j => FourStateProbability.physicalKernel (b j))
    (fun j => FourStateProbability.physicalKernel_selfAdjoint (b j))
    (by intro j; rw [← FourStateProbability.physical_projection_actual]; exact (FourStateProbability.physical_block_norms (b j)).1.le)
    (by intro j; rw [← FourStateProbability.physical_projection_actual]; exact (FourStateProbability.physical_block_norms (b j)).2.1.le)
    (by intro j; rw [← FourStateProbability.physical_projection_actual]; exact (FourStateProbability.physical_block_norms (b j)).2.2.le) n
  rwa [← FourStateProbability.physical_projection_actual] at h

/-- Quantified assembly: every actual Hilbert realization obeys the envelope,
and one fixed probability/lens Markov member attains it at every prefix.
The last conjunct exhibits the failure of every strictly smaller readout on
that same admissible member. Nothing in this conclusion is supplied as input. -/
theorem optimal_envelope {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (b : ℕ → Budget) :
    (∀ (K : Submodule 𝕜 E) [CompleteSpace K] (T : ℕ → E →L[𝕜] E),
      (∀ j, IsSelfAdjoint (T j)) →
      (∀ j, ‖K.starProjection*T j*K.starProjection‖ ≤ (b j).r) →
      (∀ j, ‖(1-K.starProjection)*T j*(1-K.starProjection)‖ ≤ (b j).s) →
      (∀ j, ‖K.starProjection*T j*(1-K.starProjection)‖ ≤ (b j).e) →
      ∀ n, ‖compressed K.starProjection T n-retained K.starProjection T n‖ ≤ envelope b n) ∧
    (RealizerProperties b ∧ ProbabilityBridge b) ∧
    (∀ n, ‖compressed FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n -
      retained FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n‖ = envelope b n) ∧
    (∀ n t, t < envelope b n →
      ¬ ‖compressed FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n -
        retained FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n‖ ≤ t) := by
  refine ⟨?_,⟨realizer_properties b,probability_bridge b⟩,?_,?_⟩
  · intro K hK T hT hr hs he n
    exact universal_upper K b T hT hr hs he n
  · exact FourStateProbability.physical_prefix_norm b
  · intro n t ht
    rw [FourStateProbability.physical_prefix_norm]
    exact not_le.mpr ht

end
end QuantitativeClosuresPaper.Enlarged.Completion
