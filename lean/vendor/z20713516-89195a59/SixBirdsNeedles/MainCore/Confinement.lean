import SixBirdsNeedles.MainCore.Ledger

/-! Measure-theoretic confinement and genuine limiting domination in a fixed Hilbert response. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ENNReal Topology
namespace SixBirdsNeedles.MainCore
open XiCore
variable {X Y ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- The positive trace is monotone in quadratic order. -/
theorem positiveTrace_mono (b : HilbertBasis ι ℝ Y) {A B : Y →L[ℝ] Y}
    (h : Loewner A B) : positiveTrace b A ≤ positiveTrace b B :=
  ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (h (b i))

/-- Zero trace means zero readout almost everywhere, not merely cancellation. -/
theorem objectLedger_trace_zero_iff (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    positiveTrace b (objectLedger μ f) = 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  rw [objectLedger_trace b μ f hf hL2,
    lintegral_eq_zero_iff' hL2.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  simp only [Filter.EventuallyEq, Pi.zero_apply, ENNReal.ofReal_eq_zero,
    sq_nonpos_iff, norm_eq_zero]

/-- Operator collapse and almost-everywhere vanishing are equivalent for the constructed ledger. -/
theorem objectLedger_zero_iff (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    objectLedger μ f = 0 ↔ ∀ᵐ x ∂μ, f x = 0 := by
  constructor
  · intro h
    apply (objectLedger_trace_zero_iff b μ f hf hL2).mp
    simp [h, positiveTrace]
  · intro h
    unfold objectLedger
    calc
      (∫ x, InnerProductSpace.rankOne ℝ (f x) (f x) ∂μ) = ∫ _x : X, (0 : Y →L[ℝ] Y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        exact InnerProductSpace.rankOne_eq_zero.mpr (Or.inl hx)
      _ = 0 := integral_zero _ _

/-- Separation only needs to hold almost everywhere on the declared visible measure. -/
theorem separation_confinement (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x) (hzero : objectLedger μ f = 0) :
    μ {x | J x ≠ x} = 0 := by
  have hz := (objectLedger_zero_iff b μ f hf hL2).mp hzero
  have hfix : ∀ᵐ x ∂μ, J x = x := by
    filter_upwards [hz, hsep] with x hx hs
    exact hs.mp hx
  exact ae_iff.mp hfix

/-- Any positive-mass atom is pointwise confined; finite positive-weight ledgers are a special case. -/
theorem positive_atom_confined (μ : Measure X) (J : X → X)
    (hconf : μ {x | J x ≠ x} = 0) (x : X) (hx : 0 < μ {x}) : J x = x := by
  by_contra h
  have hs : {x} ⊆ {y | J y ≠ y} := by
    intro y hy
    simpa only [Set.mem_singleton_iff.mp hy] using h
  have : μ {x} ≤ μ {y | J y ≠ y} := measure_mono hs
  rw [hconf] at this
  exact (not_le_of_gt hx) this

/-- Quantitative separation gives an actual measure bound via Markov's inequality.
The set can in particular be the points at least epsilon away from the fixed locus. -/
theorem quantitative_confinement (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (s : Set X) {m : ℝ} (hm : 0 < m)
    (hsep : ∀ x ∈ s, m ≤ ‖f x‖) :
    μ s ≤ positiveTrace b (objectLedger μ f) / ENNReal.ofReal (m ^ 2) := by
  rw [objectLedger_trace b μ f hf hL2]
  have hs : s ⊆ {x | ENNReal.ofReal (m ^ 2) ≤ ENNReal.ofReal (‖f x‖ ^ 2)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hm.le (hsep x hx) 2)
  exact (measure_mono hs).trans (meas_ge_le_lintegral_div
    hL2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (by simp [hm.ne']) ENNReal.ofReal_ne_top)

/-- Domination by a genuine sequence of vanishing trace budgets forces the fixed object ledger to zero. -/
theorem ledger_squeeze (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ) (B : ℕ → Y →L[ℝ] Y)
    (hdom : ∀ n, Loewner (objectLedger μ f) (B n))
    (hlim : Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) :
    objectLedger μ f = 0 := by
  have hz : positiveTrace b (objectLedger μ f) = 0 := by
    apply le_antisymm _ (zero_le _)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => positiveTrace_mono b (hdom n))
  exact (objectLedger_zero_iff b μ f hf hL2).mpr
    ((objectLedger_trace_zero_iff b μ f hf hL2).mp hz)

/-- Full fixed-ledger confinement, with the original measure and fixed locus in the conclusion. -/
theorem duality_confinement_master (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (J : X → X)
    (hf : AEStronglyMeasurable f μ) (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hsep : ∀ᵐ x ∂μ, f x = 0 ↔ J x = x) (B : ℕ → Y →L[ℝ] Y)
    (hdom : ∀ n, Loewner (objectLedger μ f) (B n))
    (hlim : Tendsto (fun n => positiveTrace b (B n)) atTop (𝓝 0)) :
    μ {x | J x ≠ x} = 0 :=
  separation_confinement b μ f J hf hL2 hsep (ledger_squeeze b μ f hf hL2 B hdom hlim)

omit [CompleteSpace Y] in
/-- Positive traces add without cancellation or ENNReal clipping. -/
theorem positiveTrace_add (b : HilbertBasis ι ℝ Y) (A B : Y →L[ℝ] Y)
    (hA : Loewner 0 A) (hB : Loewner 0 B) :
    positiveTrace b (A + B) = positiveTrace b A + positiveTrace b B := by
  have ha (y : Y) : 0 ≤ ⟪y, A y⟫_ℝ := by simpa using hA y
  have hb (y : Y) : 0 ≤ ⟪y, B y⟫_ℝ := by simpa using hB y
  simp only [positiveTrace, ContinuousLinearMap.add_apply, inner_add_right,
    ENNReal.ofReal_add (ha _) (hb _), ENNReal.tsum_add]

/-- Moving stage spaces may have different dimensions. The ambient return and tail are explicit;
the proof controls the original fixed ledger, not just a disappearing finite window. -/
theorem exhaustive_ledger_squeeze {Yn : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Yn n)] [∀ n, InnerProductSpace ℝ (Yn n)]
    [∀ n, CompleteSpace (Yn n)] (b : HilbertBasis ι ℝ Y)
    (μ : Measure X) (f : X → Y) (hf : AEStronglyMeasurable f μ)
    (hL2 : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (A B : ∀ n, Yn n →L[ℝ] Yn n) (iota : ∀ n, Yn n →L[ℝ] Y)
    (Tail : ℕ → Y →L[ℝ] Y)
    (hB : ∀ n, Loewner 0 (B n)) (hTail : ∀ n, Loewner 0 (Tail n))
    (hstage : ∀ n, Loewner (A n) (B n))
    (hexhaust : ∀ n, Loewner (objectLedger μ f)
      (iota n ∘L A n ∘L (iota n)† + Tail n))
    (hlim : Tendsto (fun n => positiveTrace b (iota n ∘L B n ∘L (iota n)†) +
      positiveTrace b (Tail n)) atTop (𝓝 0)) :
    objectLedger μ f = 0 := by
  have hp (n : ℕ) : Loewner 0 (iota n ∘L B n ∘L (iota n)†) := by
    intro y
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left (iota n)] using
      hB n (((iota n)†) y)
  apply ledger_squeeze b μ f hf hL2 (fun n => iota n ∘L B n ∘L (iota n)† + Tail n)
  · intro n y
    have hs := hstage n (((iota n)†) y)
    have he := hexhaust n y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      map_add, ← ContinuousLinearMap.adjoint_inner_left (iota n)] at he ⊢
    linarith
  · simpa only [positiveTrace_add b _ _ (hp _) (hTail _)] using hlim

end SixBirdsNeedles.MainCore
