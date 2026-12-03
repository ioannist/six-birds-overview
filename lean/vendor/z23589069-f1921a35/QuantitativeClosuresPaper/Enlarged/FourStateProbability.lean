import QuantitativeClosuresPaper.Enlarged.FourStateHilbert
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space

namespace QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability
noncomputable section
open QuantitativeClosures.Completion
open MeasureTheory QuantitativeClosuresPaper.Enlarged.FourState
open scoped ENNReal
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 300000

/-- The fixed probability carrier; all four atoms have weight 1/4. -/
def μ : Measure (Fin 4) := (1/4 : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure μ where
  measure_univ := by
    norm_num [μ]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem atom_weight (i : Fin 4) : μ {i} = 1/4 := by simp [μ]

theorem integral_uniform (f : Vec) : ∫ i, f i ∂μ = (∑ i, f i)/4 := by
  rw [μ,integral_smul_measure,integral_count]
  norm_num
  ring

def observable (f : Vec) : (Fin 4) →₂[μ] ℝ := (MemLp.of_discrete (f := f)).toLp f

theorem observable_ae (f : Vec) : observable f =ᵐ[μ] f := MemLp.coeFn_toLp _

theorem observable_inner (f g : Vec) :
    Inner.inner ℝ (observable f) (observable g) = FourState.inner f g := by
  rw [L2.inner_def]
  calc
    (∫ i, Inner.inner ℝ (observable f i) (observable g i) ∂μ) =
        ∫ i, f i*g i ∂μ := by
      apply integral_congr_ae
      filter_upwards [observable_ae f,observable_ae g] with i hf hg
      simp [hf,hg,mul_comm]
    _ = FourState.inner f g := integral_uniform _

theorem observable_norm (f : Vec) : ‖observable f‖ = L2norm f := by
  rw [← Real.sqrt_sq (norm_nonneg (observable f)),← real_inner_self_eq_norm_sq,
    observable_inner]
  rfl


def observableLinear : Vec →ₗ[ℝ] (Fin 4) →₂[μ] ℝ where
  toFun := observable
  map_add' f g := rfl
  map_smul' c f := rfl

/-- A genuine isometry onto probability L², from the fixed Walsh Hilbert coordinates. -/
def toL2 : FourStateHilbert.H →ₗᵢ[ℝ] (Fin 4) →₂[μ] ℝ where
  toLinearMap := observableLinear.comp FourStateHilbert.synthesis
  norm_map' a := by
    change ‖observable (FourStateHilbert.synthesis a)‖ = ‖a‖
    rw [observable_norm,FourStateHilbert.synthesis_norm]

theorem toL2_surjective : Function.Surjective toL2 := by
  intro f
  refine ⟨FourStateHilbert.coefficients (fun i => f i),?_⟩
  change observable (FourStateHilbert.synthesis (FourStateHilbert.coefficients (fun i => f i))) = f
  rw [FourStateHilbert.synthesis_coefficients]
  exact Lp.ext (observable_ae _)

def walshL2 : FourStateHilbert.H ≃ₗᵢ[ℝ] (Fin 4) →₂[μ] ℝ :=
  LinearIsometryEquiv.ofSurjective toL2 toL2_surjective

/-- Structural two-fiber readout independent of all budgets. -/
def lens : Fin 4 → Bool := fun i => i.val < 2

def lensAlgebra : MeasurableSpace (Fin 4) := MeasurableSpace.comap lens ⊤

theorem lensAlgebra_le : lensAlgebra ≤ (inferInstance : MeasurableSpace (Fin 4)) := le_top

def fiberFunction (f : Vec) : Bool → ℝ := fun b => if b then (f 0+f 1)/2 else (f 2+f 3)/2

theorem expectation_factor (f : Vec) : lensExpectation f = fiberFunction f ∘ lens := by
  rw [lens_fiber_average]
  funext i; fin_cases i <;> simp [fiberFunction,lens]

theorem lens_matches_q (i j : Fin 4) : lens i = lens j ↔ q i = q j := by
  fin_cases i <;> fin_cases j <;> norm_num [lens,q,x]

/-- The Boolean coding generates exactly the sigma algebra of the frozen real lens q=x. -/
theorem lensAlgebra_eq_q : lensAlgebra = MeasurableSpace.comap q (borel ℝ) := by
  classical
  apply MeasurableSpace.ext
  intro s
  constructor
  · rintro ⟨t,ht,rfl⟩
    let u : Set ℝ := (if true ∈ t then {1} else ∅) ∪ (if false ∈ t then {-1} else ∅)
    refine ⟨u,?_,?_⟩
    · dsimp [u]
      apply MeasurableSet.union <;> split_ifs <;> simp
    · ext i
      by_cases hT : true ∈ t <;> by_cases hF : false ∈ t
      all_goals fin_cases i <;> simp [u,hT,hF,lens,q,x] <;> norm_num
  · rintro ⟨u,hu,rfl⟩
    let t : Set Bool := {b | if b then (1:ℝ) ∈ u else (-1:ℝ) ∈ u}
    refine ⟨t,MeasurableSet.of_discrete,?_⟩
    ext i; fin_cases i <;> simp [t,lens,q,x]

theorem expectation_measurable (f : Vec) : StronglyMeasurable[lensAlgebra] (lensExpectation f) := by
  rw [expectation_factor]
  apply Measurable.stronglyMeasurable
  exact (measurable_of_finite (fiberFunction f)).comp (Measurable.of_comap_le le_rfl)

/-- A measurable lens set contains both or neither state of each fiber. -/
theorem lens_set_fibers (s : Set (Fin 4)) (hs : MeasurableSet[lensAlgebra] s) :
    (0 ∈ s ↔ 1 ∈ s) ∧ (2 ∈ s ↔ 3 ∈ s) := by
  obtain ⟨t,ht,rfl⟩ := hs
  simp [Set.mem_preimage,lens]

theorem expectation_setIntegral (f : Vec) (s : Set (Fin 4))
    (hs : MeasurableSet[lensAlgebra] s) :
    ∫ i in s, lensExpectation f i ∂μ = ∫ i in s, f i ∂μ := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := s)),
      ← integral_indicator (MeasurableSet.of_discrete (s := s)),integral_uniform,integral_uniform]
  obtain ⟨h01,h23⟩ := lens_set_fibers s hs
  simp only [Fin.sum_univ_succ]
  rw [lens_fiber_average]
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h2 : (2 : Fin 4) ∈ s
  all_goals
    have h1 : (1 : Fin 4) ∈ s ↔ (0 : Fin 4) ∈ s := h01.symm
    have h3 : (3 : Fin 4) ∈ s ↔ (2 : Fin 4) ∈ s := h23.symm
    simp [Set.indicator,h0,h2,h1,h3]
    <;> ring

/-- The actual conditional expectation uniqueness bridge for the two structural fibers. -/
theorem expectation_condExp (f : Vec) : lensExpectation f =ᵐ[μ] μ[f | lensAlgebra] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq lensAlgebra_le Integrable.of_finite
  · intro s hs hfinite
    exact Integrable.of_finite.integrableOn
  · intro s hs hfinite
    exact expectation_setIntegral f s hs
  · exact (expectation_measurable f).aestronglyMeasurable

theorem mean_coefficient (f : Vec) : ∫ i, f i ∂μ = coeff f 0 := by
  rw [integral_uniform]
  simp [coeff,FourState.inner,one]

theorem centered_mean (a : FourStateHilbert.H) :
    a ∈ FourStateHilbert.centered ↔ ∫ i, FourStateHilbert.synthesis a i ∂μ = 0 := by
  rw [mean_coefficient]
  change a 0 = 0 ↔ coeff (synth (WithLp.ofLp a)) 0 = 0
  rw [coeff_synth]

theorem expectation_centered (f : Vec) (hf : coeff f 0 = 0) : lensExpectation f = P f := by
  simp [lensExpectation,P,hf]

def expectationLinear : Vec →ₗ[ℝ] Vec where
  toFun := lensExpectation
  map_add' f g := by
    funext i; simp [lensExpectation,coeff,FourState.inner,synth,Fin.sum_univ_succ]; ring
  map_smul' c f := by
    funext i; simp [lensExpectation,coeff,FourState.inner,synth,Fin.sum_univ_succ]; ring

/-- Actual continuous kernel on probability L², transported by the proved isometry. -/
def kernelL2 (b : Budget) : ((Fin 4) →₂[μ] ℝ) →L[ℝ] ((Fin 4) →₂[μ] ℝ) :=
  walshL2.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    FourStateHilbert.lift (linearKernel b) ∘L
    walshL2.symm.toContinuousLinearEquiv.toContinuousLinearMap

def expectationL2 : ((Fin 4) →₂[μ] ℝ) →L[ℝ] ((Fin 4) →₂[μ] ℝ) :=
  walshL2.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    FourStateHilbert.lift expectationLinear ∘L
    walshL2.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem walshL2_apply (a : FourStateHilbert.H) :
    walshL2 a = observable (FourStateHilbert.synthesis a) := rfl

@[simp] theorem walshL2_symm_observable (f : Vec) :
    walshL2.symm (observable f) = FourStateHilbert.coefficients f := by
  apply walshL2.injective
  simp

@[simp] theorem kernelL2_observable (b : Budget) (f : Vec) :
    kernelL2 b (observable f) = observable (applyKernel b f) := by
  simp [kernelL2,FourStateHilbert.lift_apply,linearKernel]

@[simp] theorem expectationL2_observable (f : Vec) :
    expectationL2 (observable f) = observable (lensExpectation f) := by
  simp [expectationL2,FourStateHilbert.lift_apply,expectationLinear]

theorem actual_conditional_expectation (f : Vec) :
    expectationL2 (observable f) =ᵐ[μ] μ[f | lensAlgebra] := by
  rw [expectationL2_observable]
  exact (observable_ae _).trans (expectation_condExp f)

theorem actual_kernel_nonnegative (b : Budget) (f : Vec) (hf : ∀ i, 0 ≤ f i) :
    ∀ i, 0 ≤ applyKernel b f i := by
  intro i
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (entry_nonneg b i j) (hf j))

theorem actual_kernel_constants (b : Budget) : applyKernel b one = one := by
  funext i
  simpa [applyKernel,one] using row_sum b i

theorem actual_kernel_mean (b : Budget) (f : Vec) :
    ∫ i, applyKernel b f i ∂μ = ∫ i, f i ∂μ := by
  rw [mean_coefficient,mean_coefficient,action_coeff]
  rfl

theorem actual_detailed_balance (b : Budget) (i j : Fin 4) :
    (μ {i}).toReal * kernel b i j = (μ {j}).toReal * kernel b j i := by
  rw [symmetric b i j,atom_weight,atom_weight]

theorem actual_kernel_psd (b : Budget) (f : (Fin 4) →₂[μ] ℝ) :
    0 ≤ Inner.inner ℝ f (kernelL2 b f) := by
  have hf : observable (fun i => f i) = f := Lp.ext (observable_ae _)
  rw [← hf,kernelL2_observable,observable_inner]
  exact psd b _

theorem actual_kernel_selfAdjoint (b : Budget) : IsSelfAdjoint (kernelL2 b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hf : observable (fun i => f i) = f := Lp.ext (observable_ae _)
  have hg : observable (fun i => g i) = g := Lp.ext (observable_ae _)
  change Inner.inner ℝ (kernelL2 b f) g = Inner.inner ℝ f (kernelL2 b g)
  rw [← hf,← hg,kernelL2_observable,kernelL2_observable,observable_inner,observable_inner]
  simp only [FourState.inner,applyKernel,Fin.sum_univ_succ]
  simp only [kernel]
  ring

/-- On L² every equivalence class has a representative on the finite carrier;
mean zero is precisely the Walsh zero-constant-coordinate condition. -/
theorem L2_centered_mean (f : (Fin 4) →₂[μ] ℝ) :
    (walshL2.symm f) 0 = 0 ↔ ∫ i, f i ∂μ = 0 := by
  have hf : observable (fun i => f i) = f := Lp.ext (observable_ae _)
  conv_lhs => rw [← hf,walshL2_symm_observable]
  change coeff (fun i => f i) 0 = 0 ↔ _
  rw [mean_coefficient]

/-- Trivial redundancy acts identically, so every observable is physical. -/
def redundancyAction (_ : Unit) (i : Fin 4) : Fin 4 := i

theorem trivial_redundancy (f : Vec) : ∀ g : Unit, f ∘ redundancyAction g = f := fun _ => rfl

/-- The physical centered Hilbert space embedded isometrically in genuine L². -/
def centeredEmbedding : FourStateHilbert.centered →ₗᵢ[ℝ] ((Fin 4) →₂[μ] ℝ) where
  toLinearMap := walshL2.toLinearMap.comp FourStateHilbert.centered.subtype
  norm_map' a := walshL2.norm_map a.val

@[simp] theorem centeredEmbedding_apply (a : FourStateHilbert.centered) :
    centeredEmbedding a = walshL2 a.val := rfl

theorem centeredEmbedding_mean (a : FourStateHilbert.centered) :
    ∫ i, centeredEmbedding a i ∂μ = 0 := by
  rw [centeredEmbedding_apply,walshL2_apply]
  rw [integral_congr_ae (observable_ae _)]
  exact (centered_mean a.val).mp a.property

theorem centeredEmbedding_range (f : (Fin 4) →₂[μ] ℝ) :
    f ∈ centeredEmbedding.toLinearMap.range ↔ ∫ i, f i ∂μ = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact centeredEmbedding_mean a
  · intro hf
    let a : FourStateHilbert.centered := ⟨walshL2.symm f,(L2_centered_mean f).mpr hf⟩
    exact ⟨a,walshL2.apply_symm_apply f⟩

def physicalL2 : Submodule ℝ ((Fin 4) →₂[μ] ℝ) := centeredEmbedding.toLinearMap.range

instance physicalNormedSpace : NormedSpace ℝ physicalL2 := Submodule.normedSpace physicalL2
instance physicalInnerProductSpace : InnerProductSpace ℝ physicalL2 := Submodule.innerProductSpace physicalL2

def centeredL2Equiv : FourStateHilbert.centered ≃ₗᵢ[ℝ] physicalL2 :=
  centeredEmbedding.equivRange

theorem kernel_centered_intertwining (b : Budget) (a : FourStateHilbert.centered) :
    kernelL2 b (centeredEmbedding a) = centeredEmbedding (FourStateHilbert.centeredKernel b a) := by
  rw [centeredEmbedding_apply,centeredEmbedding_apply,walshL2_apply,kernelL2_observable]
  change observable (applyKernel b (FourStateHilbert.synthesis a.val)) =
    walshL2 (FourStateHilbert.lift (linearKernel b) a.val)
  rw [FourStateHilbert.lift_apply,walshL2_apply,FourStateHilbert.synthesis_coefficients]
  rfl

theorem expectation_centered_intertwining (a : FourStateHilbert.centered) :
    expectationL2 (centeredEmbedding a) = centeredEmbedding (FourStateHilbert.centeredP a) := by
  rw [centeredEmbedding_apply,centeredEmbedding_apply,walshL2_apply,expectationL2_observable]
  have hc : coeff (FourStateHilbert.synthesis a.val) 0 = 0 := by
    change coeff (synth (WithLp.ofLp a.val)) 0 = 0
    rw [coeff_synth]
    exact a.property
  rw [expectation_centered _ hc]
  change observable (P (FourStateHilbert.synthesis a.val)) =
    walshL2 (FourStateHilbert.lift FourStateHilbert.projectionLinear a.val)
  rw [FourStateHilbert.lift_apply,walshL2_apply,FourStateHilbert.synthesis_coefficients]
  rfl

theorem physicalL2_closed : IsClosed (physicalL2 : Set ((Fin 4) →₂[μ] ℝ)) :=
  centeredEmbedding.isometry.antilipschitz.isClosed_range centeredEmbedding.isometry.uniformContinuous

instance : CompleteSpace physicalL2 := physicalL2_closed.completeSpace_coe

/-- Conjugation transports actual centered operators to the actual mean-zero L² subspace. -/
def transport : (FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) ≃⋆ₐ[ℝ]
    (physicalL2 →L[ℝ] physicalL2) := centeredL2Equiv.conjStarAlgEquiv

theorem transport_norm (T : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) :
    ‖transport T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro a
    change ‖centeredL2Equiv (T (centeredL2Equiv.symm a))‖ ≤ ‖T‖*‖a‖
    rw [centeredL2Equiv.norm_map]
    simpa using ContinuousLinearMap.le_opNorm T (centeredL2Equiv.symm a)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (transport T))
    intro a
    have h := ContinuousLinearMap.le_opNorm (transport T) (centeredL2Equiv a)
    change ‖centeredL2Equiv (T (centeredL2Equiv.symm (centeredL2Equiv a)))‖ ≤
      ‖transport T‖ * ‖centeredL2Equiv a‖ at h
    simpa using h

abbrev physicalKernel (b : Budget) := transport (FourStateHilbert.centeredKernel b)
abbrev physicalP := transport FourStateHilbert.centeredP

theorem physicalKernel_restriction (b : Budget) (f : physicalL2) :
    (physicalKernel b f : (Fin 4) →₂[μ] ℝ) = kernelL2 b f.val := by
  change centeredEmbedding (FourStateHilbert.centeredKernel b (centeredL2Equiv.symm f)) = _
  rw [← kernel_centered_intertwining]
  have he : centeredEmbedding (centeredL2Equiv.symm f) = f.val :=
    congrArg Subtype.val (centeredL2Equiv.apply_symm_apply f)
  rw [he]

theorem physicalP_condExp (f : physicalL2) :
    (physicalP f : (Fin 4) →₂[μ] ℝ) =ᵐ[μ] μ[(fun i => f.val i) | lensAlgebra] := by
  have he : centeredEmbedding (centeredL2Equiv.symm f) = f.val :=
    congrArg Subtype.val (centeredL2Equiv.apply_symm_apply f)
  have h := expectation_centered_intertwining (centeredL2Equiv.symm f)
  rw [he] at h
  change expectationL2 f.val = (physicalP f : (Fin 4) →₂[μ] ℝ) at h
  rw [← h]
  have hf : observable (fun i => f.val i) = f.val := Lp.ext (observable_ae _)
  conv_lhs => rw [← hf]
  exact actual_conditional_expectation _

theorem transport_mul (T U : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) :
    transport (T*U) = transport T * transport U := transport.toAlgEquiv.map_mul T U

theorem transport_sub (T U : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) :
    transport (T-U) = transport T - transport U := transport.toAlgEquiv.toRingEquiv.map_sub T U

theorem transport_one : transport (1 : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) = 1 :=
  transport.toAlgEquiv.map_one

theorem physical_projection_idempotent : physicalP*physicalP=physicalP := by
  rw [← transport_mul,FourStateHilbert.centered_idempotent]

theorem physical_projection_selfAdjoint : IsSelfAdjoint physicalP := by
  change star (transport FourStateHilbert.centeredP) = transport FourStateHilbert.centeredP
  have h := transport.map_star' FourStateHilbert.centeredP
  change transport (star FourStateHilbert.centeredP) = star (transport FourStateHilbert.centeredP) at h
  rw [FourStateHilbert.centered_projection_selfAdjoint.star_eq] at h
  exact h.symm

instance : CompleteSpace physicalP.range :=
  (ContinuousLinearMap.IsIdempotentElem.isClosed_range physical_projection_idempotent).completeSpace_coe

theorem physical_projection_actual : physicalP=physicalP.range.starProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp
    ⟨physical_projection_idempotent,physical_projection_selfAdjoint⟩).choose_spec

theorem physicalKernel_selfAdjoint (b : Budget) : IsSelfAdjoint (physicalKernel b) := by
  change star (transport (FourStateHilbert.centeredKernel b)) = transport (FourStateHilbert.centeredKernel b)
  have h := transport.map_star' (FourStateHilbert.centeredKernel b)
  change transport (star (FourStateHilbert.centeredKernel b)) = star (transport (FourStateHilbert.centeredKernel b)) at h
  rw [(FourStateHilbert.centered_kernel_selfAdjoint b).star_eq] at h
  exact h.symm

theorem physicalKernel_psd (b : Budget) (f : physicalL2) :
    0 ≤ Inner.inner ℝ f (physicalKernel b f) := by
  change 0 ≤ Inner.inner ℝ f.val (physicalKernel b f : (Fin 4) →₂[μ] ℝ)
  rw [physicalKernel_restriction]
  exact actual_kernel_psd b f.val

theorem physical_block_norms (b : Budget) :
    ‖physicalP*physicalKernel b*physicalP‖ = b.r ∧
    ‖(1-physicalP)*physicalKernel b*(1-physicalP)‖ = b.s ∧
    ‖physicalP*physicalKernel b*(1-physicalP)‖ = b.e := by
  have hQ : 1-physicalP = transport FourStateHilbert.centeredQ := by
    rw [FourStateHilbert.centered_complement,transport_sub,transport_one]
  rw [hQ]
  constructor
  · rw [← transport_mul,← transport_mul,transport_norm,FourStateHilbert.centered_retained_norm]
  constructor
  · rw [← transport_mul,← transport_mul,transport_norm,FourStateHilbert.centered_hidden_norm]
  · rw [← transport_mul,← transport_mul,transport_norm,FourStateHilbert.centered_leakage_norm]

theorem transport_full (P : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered)
    (T : ℕ → FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) (n : ℕ) :
    transport (QuantitativeClosures.Completion.full P T n) = QuantitativeClosures.Completion.full (transport P) (fun j => transport (T j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [QuantitativeClosures.Completion.full,transport_mul,ih]

theorem transport_retained (P : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered)
    (T : ℕ → FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered) (n : ℕ) :
    transport (QuantitativeClosures.Completion.retained P T n) = QuantitativeClosures.Completion.retained (transport P) (fun j => transport (T j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [QuantitativeClosures.Completion.retained,transport_mul,ih]

theorem physical_prefix_norm (b : ℕ → Budget) (n : ℕ) :
    ‖QuantitativeClosures.Completion.compressed physicalP (fun j => physicalKernel (b j)) n -
      QuantitativeClosures.Completion.retained physicalP (fun j => physicalKernel (b j)) n‖ =
      matrixProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r := by
  have h : QuantitativeClosures.Completion.compressed physicalP (fun j => physicalKernel (b j)) n -
      QuantitativeClosures.Completion.retained physicalP (fun j => physicalKernel (b j)) n =
      transport (QuantitativeClosures.Completion.compressed FourStateHilbert.centeredP (fun j => FourStateHilbert.centeredKernel (b j)) n -
        QuantitativeClosures.Completion.retained FourStateHilbert.centeredP (fun j => FourStateHilbert.centeredKernel (b j)) n) := by
    simp only [transport_sub,QuantitativeClosures.Completion.compressed,transport_mul,transport_full,transport_retained]
  rw [h,transport_norm,FourStateHilbert.actual_prefix_norm]

/-- All atoms have positive mass, so almost-everywhere statements are pointwise here. -/
theorem ae_uniform_iff (p : Fin 4 → Prop) : (∀ᵐ i ∂μ, p i) ↔ ∀ i, p i := by
  have hmass : (1/4 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [μ,ae_iff,Measure.smul_apply]
  simp only [smul_eq_mul,mul_eq_zero,hmass,false_or,Measure.count_eq_zero_iff]
  constructor
  · intro hs i
    by_contra hi
    have hx : i ∈ ({a | ¬p a} : Set (Fin 4)) := hi
    rw [hs] at hx
    exact hx
  · intro h
    ext i
    simp [h i]

theorem kernelL2_positive (b : Budget) (f : (Fin 4) →₂[μ] ℝ)
    (hf : ∀ᵐ i ∂μ, 0 ≤ f i) : ∀ᵐ i ∂μ, 0 ≤ kernelL2 b f i := by
  have hpoint := (ae_uniform_iff _).mp hf
  have hrep : observable (fun i => f i) = f := Lp.ext (observable_ae _)
  have he : kernelL2 b f = observable (applyKernel b (fun i => f i)) := by
    nth_rw 1 [← hrep]
    exact kernelL2_observable b _
  rw [he]
  filter_upwards [observable_ae (applyKernel b (fun i => f i))] with i hi
  rw [hi]
  exact actual_kernel_nonnegative b _ hpoint i

theorem kernelL2_constants (b : Budget) : kernelL2 b (observable one) = observable one := by
  rw [kernelL2_observable,actual_kernel_constants]

theorem kernelL2_invariant (b : Budget) (f : (Fin 4) →₂[μ] ℝ) :
    ∫ i, kernelL2 b f i ∂μ = ∫ i, f i ∂μ := by
  have hrep : observable (fun i => f i) = f := Lp.ext (observable_ae _)
  have he : kernelL2 b f = observable (applyKernel b (fun i => f i)) := by
    nth_rw 1 [← hrep]
    exact kernelL2_observable b _
  rw [he,integral_congr_ae (observable_ae _),actual_kernel_mean]

/-- Full-space constant part J; the full expectation is J + Px. -/
def constantLinear : Vec →ₗ[ℝ] Vec := expectationLinear - FourStateHilbert.projectionLinear

theorem lift_expectation (a : FourStateHilbert.H) :
    FourStateHilbert.lift expectationLinear a = WithLp.toLp 2 ![a 0,a 1,0,0] := by
  simp [FourStateHilbert.lift_apply,expectationLinear,FourStateHilbert.coefficients,
    FourStateHilbert.synthesis,lensExpectation,coeff_synth]

theorem full_expectation_split :
    FourStateHilbert.lift expectationLinear = FourStateHilbert.lift constantLinear +
      FourStateHilbert.lift FourStateHilbert.projectionLinear := by
  apply ContinuousLinearMap.ext
  intro a
  change FourStateHilbert.coefficients (expectationLinear (FourStateHilbert.synthesis a)) =
    FourStateHilbert.coefficients ((expectationLinear-FourStateHilbert.projectionLinear) (FourStateHilbert.synthesis a)) +
    FourStateHilbert.coefficients (FourStateHilbert.projectionLinear (FourStateHilbert.synthesis a))
  rw [LinearMap.sub_apply,map_sub]
  abel

theorem full_complement : FourStateHilbert.lift FourStateHilbert.hiddenLinear =
    1-FourStateHilbert.lift expectationLinear := by
  apply ContinuousLinearMap.ext
  intro a
  change FourStateHilbert.lift FourStateHilbert.hiddenLinear a = a-FourStateHilbert.lift expectationLinear a
  rw [FourStateHilbert.lift_hidden,lift_expectation]
  apply WithLp.ofLp_injective
  funext i; fin_cases i <;> simp

end
end QuantitativeClosuresPaper.Enlarged.Completion.FourStateProbability
