import QuantitativeClosuresPaper.Enlarged.OptimalEnvelope
noncomputable section
namespace QuantitativeClosuresPaper.Enlarged.Optimality
open QuantitativeClosuresPaper.Enlarged QuantitativeClosuresPaper.Enlarged.Completion
open QuantitativeClosures.Completion QuantitativeClosuresPaper.Enlarged.FourState
set_option maxHeartbeats 1000000

def zeroBudget : Budget := ⟨0, 0, 0, by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num, by norm_num⟩
def sequence (bs : List Budget) (j : ℕ) : Budget := bs[j]?.getD zeroBudget
def listEnvelope (bs : List Budget) : ℝ := envelope (sequence bs) bs.length

theorem prefix_sequence (bs : List Budget) :
    List.ofFn (fun j : Fin bs.length => sequence bs j) = bs := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [sequence]

/-- Natural larger class on the fixed physical Hilbert carrier: every self-adjoint
operator sequence satisfying the three block inequalities, without requiring Markovness. -/
def Admissible (b : ℕ → Budget)
    (T : ℕ → FourStateProbability.physicalL2 →L[ℝ] FourStateProbability.physicalL2) : Prop :=
  (∀ j, IsSelfAdjoint (T j)) ∧
  (∀ j, ‖FourStateProbability.physicalP*T j*FourStateProbability.physicalP‖ ≤ (b j).r) ∧
  (∀ j, ‖(1-FourStateProbability.physicalP)*T j*(1-FourStateProbability.physicalP)‖ ≤ (b j).s) ∧
  (∀ j, ‖FourStateProbability.physicalP*T j*(1-FourStateProbability.physicalP)‖ ≤ (b j).e)

theorem actual_member (b : ℕ → Budget) :
    Admissible b (fun j => FourStateProbability.physicalKernel (b j)) := by
  refine ⟨fun j => FourStateProbability.physicalKernel_selfAdjoint (b j), ?_, ?_, ?_⟩
  · intro j; exact (FourStateProbability.physical_block_norms (b j)).1.le
  · intro j; exact (FourStateProbability.physical_block_norms (b j)).2.1.le
  · intro j; exact (FourStateProbability.physical_block_norms (b j)).2.2.le

def Bounds (R : List Budget → ℝ) : Prop :=
  ∀ (b : ℕ → Budget) (T : ℕ → FourStateProbability.physicalL2 →L[ℝ] FourStateProbability.physicalL2),
    Admissible b T → ∀ n,
    ‖compressed FourStateProbability.physicalP T n - retained FourStateProbability.physicalP T n‖ ≤
      R (List.ofFn (fun j : Fin n => b j))

theorem readout_lower (R : List Budget → ℝ) (hR : Bounds R) :
    (∀ b n, envelope b n ≤ R (List.ofFn (fun j : Fin n => b j))) ∧
    (∀ bs, listEnvelope bs ≤ R bs) ∧
    (∀ (bs : List Budget) (n : ℕ), listEnvelope (bs.take n) ≤ R (bs.take n)) := by
  have h : ∀ b n, envelope b n ≤ R (List.ofFn (fun j : Fin n => b j)) := by
    intro b n
    have hr := hR b (fun j => FourStateProbability.physicalKernel (b j)) (actual_member b) n
    rwa [FourStateProbability.physical_prefix_norm] at hr
  have hl : ∀ (bs : List Budget), listEnvelope bs ≤ R bs := by
    intro bs
    simpa only [prefix_sequence] using h (sequence bs) bs.length
  exact ⟨h, hl, fun bs n => hl (bs.take n)⟩

theorem envelope_prefix_congr (b c : ℕ → Budget) (n : ℕ) (h : ∀ j, j < n → b j = c j) :
    envelope b n = envelope c n := by
  have hm : ∀ k, k ≤ n → matrixProduct b k = matrixProduct c k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change M (b k) * matrixProduct b k = M (c k) * matrixProduct c k
      rw [h k (by omega), ih (by omega)]
  unfold envelope
  rw [hm n le_rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem listEnvelope_prefix (b : ℕ → Budget) (n : ℕ) :
    listEnvelope (List.ofFn (fun j : Fin n => b j)) = envelope b n := by
  unfold listEnvelope
  simp only [List.length_ofFn]
  apply envelope_prefix_congr
  intro j hj
  simp [sequence, hj]

/-- Concrete instance of the readout predicate: the envelope itself bounds the full class. -/
theorem envelope_bounds : Bounds listEnvelope := by
  intro b T hT n
  rw [listEnvelope_prefix]
  have h := universal_upper FourStateProbability.physicalP.range b T hT.1
    (by intro j; rw [← FourStateProbability.physical_projection_actual]; exact hT.2.1 j)
    (by intro j; rw [← FourStateProbability.physical_projection_actual]; exact hT.2.2.1 j)
    (by intro j; rw [← FourStateProbability.physical_projection_actual]; exact hT.2.2.2 j) n
  rwa [← FourStateProbability.physical_projection_actual] at h

/-- K12: one quantified theorem, unrestricted Hilbert upper half, simultaneous physical
attainment, and quantified optimality of every budget-list readout at every prefix. -/
theorem optimal_envelope {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (b : ℕ → Budget) :
    (∀ (K : Submodule 𝕜 E) [CompleteSpace K] (T : ℕ → E →L[𝕜] E)
      (c : ℕ → Rates), (∀ j, IsSelfAdjoint (T j)) →
      (∀ j, ‖K.starProjection*T j*K.starProjection‖ ≤ (c j).r) →
      (∀ j, ‖(1-K.starProjection)*T j*(1-K.starProjection)‖ ≤ (c j).s) →
      (∀ j, ‖K.starProjection*T j*(1-K.starProjection)‖ ≤ (c j).e) →
      ∀ n, ‖compressed K.starProjection T n-retained K.starProjection T n‖ ≤
        comparisonProduct c n 0 0 - ∏ j ∈ Finset.range n, (c j).r) ∧
    (∀ (K : Submodule 𝕜 E) [CompleteSpace K] (T : ℕ → E →L[𝕜] E),
      (∀ j, IsSelfAdjoint (T j)) →
      (∀ j, ‖K.starProjection*T j*K.starProjection‖ ≤ (b j).r) →
      (∀ j, ‖(1-K.starProjection)*T j*(1-K.starProjection)‖ ≤ (b j).s) →
      (∀ j, ‖K.starProjection*T j*(1-K.starProjection)‖ ≤ (b j).e) →
      ∀ n, ‖compressed K.starProjection T n-retained K.starProjection T n‖ ≤ envelope b n) ∧
    (RealizerProperties b ∧ ProbabilityBridge b) ∧
    (∀ n, ‖compressed FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n -
      retained FourStateProbability.physicalP (fun j => FourStateProbability.physicalKernel (b j)) n‖ = envelope b n) ∧
    (∀ R : List Budget → ℝ, Bounds R →
      (∀ bs, listEnvelope bs ≤ R bs) ∧
      (∀ (bs : List Budget) (n : ℕ), listEnvelope (bs.take n) ≤ R (bs.take n)) ∧
      (∀ c n, envelope c n ≤ R (List.ofFn (fun j : Fin n => c j)))) := by
  refine ⟨?_, ?_, ⟨realizer_properties b, probability_bridge b⟩,
    FourStateProbability.physical_prefix_norm b, ?_⟩
  · intro K hK T c hT hr hs he n
    exact hilbert_envelope K T hT c hr hs he n
  · intro K hK T hT hr hs he n
    exact universal_upper K b T hT hr hs he n
  · intro R hR
    have h := readout_lower R hR
    exact ⟨h.2.1, h.2.2, h.1⟩
end QuantitativeClosuresPaper.Enlarged.Optimality
