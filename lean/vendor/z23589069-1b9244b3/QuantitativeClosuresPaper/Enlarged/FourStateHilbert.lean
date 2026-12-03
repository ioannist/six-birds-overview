import QuantitativeClosuresPaper.Enlarged.Paths
import QuantitativeClosures.Completion.HilbertEnvelope
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace QuantitativeClosuresPaper.Enlarged.Completion.FourStateHilbert
noncomputable section
open QuantitativeClosures.Completion
open QuantitativeClosuresPaper.Enlarged.FourState
abbrev H := EuclideanSpace ℝ (Fin 4)

def synthesis : H →ₗ[ℝ] Vec where
  toFun a := synth (WithLp.ofLp a)
  map_add' a b := by
    funext i; simp [synth]; ring
  map_smul' c a := by
    funext i; simp [synth]; ring

def coefficients : Vec →ₗ[ℝ] H where
  toFun f := WithLp.toLp 2 (coeff f)
  map_add' f g := by
    apply WithLp.ofLp_injective
    funext i; fin_cases i <;> simp [coeff,FourState.inner,Fin.sum_univ_succ] <;> ring
  map_smul' c f := by
    apply WithLp.ofLp_injective
    funext i; fin_cases i <;> simp [coeff,FourState.inner,Fin.sum_univ_succ] <;> ring

@[simp] theorem coefficients_synthesis (a : H) : coefficients (synthesis a) = a := by
  change WithLp.toLp 2 (coeff (synth (WithLp.ofLp a))) = a
  rw [coeff_synth]
@[simp] theorem synthesis_coefficients (f : Vec) : synthesis (coefficients f) = f := reconstruct f

theorem synthesis_norm (a : H) : L2norm (synthesis a) = ‖a‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [L2norm,synthesis,LinearMap.coe_mk,AddHom.coe_mk,normSq_synth,
    Real.norm_eq_abs,sq_abs]

theorem coefficients_norm (f : Vec) : ‖coefficients f‖ = L2norm f := by
  rw [← synthesis_norm, synthesis_coefficients]

/-- Every transported operator is constructed from an actual linear map. -/
def lift (T : Vec →ₗ[ℝ] Vec) : H →L[ℝ] H :=
  (coefficients.comp (T.comp synthesis)).toContinuousLinearMap

@[simp] theorem lift_apply (T : Vec →ₗ[ℝ] Vec) (a : H) :
    lift T a = coefficients (T (synthesis a)) := rfl

theorem lift_norm {T : Vec →ₗ[ℝ] Vec} {r : ℝ} (h : ExactNorm T r) : ‖lift T‖ = r := by
  obtain ⟨hb,f,hc,hu,he⟩ := exactNorm_L2 h
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ h.1
    intro a
    simpa only [lift_apply,coefficients_norm,synthesis_norm] using hb (synthesis a)
  · have hf : ‖coefficients f‖ = 1 := by rw [coefficients_norm,hu]
    have hout : ‖lift T (coefficients f)‖ = r := by
      rw [lift_apply,synthesis_coefficients,coefficients_norm,he]
    have hn := ContinuousLinearMap.le_opNorm (lift T) (coefficients f)
    rwa [hf,hout,mul_one] at hn

def projectionLinear : Vec →ₗ[ℝ] Vec where
  toFun := P
  map_add' f g := by
    funext i; simp [P,coeff,FourState.inner,synth,Fin.sum_univ_succ]; ring
  map_smul' c f := by
    funext i; simp [P,coeff,FourState.inner,synth,Fin.sum_univ_succ]; ring

def hiddenLinear : Vec →ₗ[ℝ] Vec where
  toFun := Q
  map_add' f g := by
    funext i; simp [Q,coeff,FourState.inner,synth,Fin.sum_univ_succ]; ring
  map_smul' c f := by
    funext i; simp [Q,coeff,FourState.inner,synth,Fin.sum_univ_succ]; ring

def propagationLinear (b : ℕ → Budget) : ℕ → Vec →ₗ[ℝ] Vec
  | 0 => LinearMap.id
  | n+1 => (linearKernel (b n)).comp (propagationLinear b n)
def retainedLinear (b : ℕ → Budget) : ℕ → Vec →ₗ[ℝ] Vec
  | 0 => projectionLinear
  | n+1 => projectionLinear.comp ((linearKernel (b n)).comp (retainedLinear b n))

@[simp] theorem propagationLinear_apply (b : ℕ → Budget) (n : ℕ) (f : Vec) :
    propagationLinear b n f = propagate b n f := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [propagationLinear,propagate] using congrArg (applyKernel (b n)) ih
@[simp] theorem retainedLinear_apply (b : ℕ → Budget) (n : ℕ) (f : Vec) :
    retainedLinear b n f = retainedProduct b n f := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [retainedLinear,retainedProduct] using congrArg (fun g => P (applyKernel (b n) g)) ih

def prefixLinear (b : ℕ → Budget) (n : ℕ) : Vec →ₗ[ℝ] Vec :=
  projectionLinear.comp ((propagationLinear b n).comp projectionLinear) - retainedLinear b n

theorem prefix_operator_norm (b : ℕ → Budget) (n : ℕ) :
    ‖lift (prefixLinear b n)‖ = matrixProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r := by
  apply lift_norm
  have heq : (prefixLinear b n : Vec → Vec) =
      (fun f i => P (propagate b n (P f)) i - retainedProduct b n f i) := by
    funext f i
    change P (propagationLinear b n (P f)) i - retainedLinear b n f i = _
    rw [propagationLinear_apply,retainedLinear_apply]
  rw [heq]
  exact prefix_exact_norm b n

theorem retained_operator_norm (b : Budget) :
    ‖lift (projectionLinear.comp ((linearKernel b).comp projectionLinear))‖ = b.r :=
  lift_norm (retained_norm b)
theorem hidden_operator_norm (b : Budget) :
    ‖lift (hiddenLinear.comp ((linearKernel b).comp hiddenLinear))‖ = b.s :=
  lift_norm (hidden_norm b)
theorem leakage_operator_norm (b : Budget) :
    ‖lift (projectionLinear.comp ((linearKernel b).comp hiddenLinear))‖ = b.e :=
  lift_norm (leakage_norm b)

/-- The closed physical centered subspace in Walsh coordinates. -/
def centered : Submodule ℝ H := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).ker

@[simp] theorem mem_centered (a : H) : a ∈ centered ↔ a 0 = 0 := Iff.rfl
theorem centered_closed : IsClosed (centered : Set H) :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).isClosed_ker
instance : CompleteSpace centered := centered_closed.completeSpace_coe

def PreservesCenter (T : Vec →ₗ[ℝ] Vec) : Prop :=
  ∀ f, coeff f 0 = 0 → coeff (T f) 0 = 0

theorem projection_center : PreservesCenter projectionLinear := by
  intro f hf
  simp [projectionLinear,P,coeff_synth]
theorem hidden_center : PreservesCenter hiddenLinear := by
  intro f hf
  simp [hiddenLinear,Q,coeff_synth]
theorem kernel_center (b : Budget) : PreservesCenter (linearKernel b) := by
  intro f hf
  simpa [linearKernel,action_coeff] using hf

theorem comp_center {T U : Vec →ₗ[ℝ] Vec} (hT : PreservesCenter T) (hU : PreservesCenter U) :
    PreservesCenter (T.comp U) := fun f hf => hT _ (hU f hf)
theorem sub_center {T U : Vec →ₗ[ℝ] Vec} (hT : PreservesCenter T) (hU : PreservesCenter U) :
    PreservesCenter (T-U) := by
  intro f hf
  have hc : coefficients ((T-U) f) = coefficients (T f) - coefficients (U f) := by simp
  have he := congrArg (fun a : H => a 0) hc
  simpa [coefficients,hT f hf,hU f hf] using he

theorem propagation_center (b : ℕ → Budget) (n : ℕ) : PreservesCenter (propagationLinear b n) := by
  induction n with
  | zero => exact fun f hf => hf
  | succ n ih => exact comp_center (kernel_center _) ih

theorem retained_center (b : ℕ → Budget) (n : ℕ) : PreservesCenter (retainedLinear b n) := by
  induction n with
  | zero => exact projection_center
  | succ n ih => exact comp_center projection_center (comp_center (kernel_center _) ih)

theorem prefix_center (b : ℕ → Budget) (n : ℕ) : PreservesCenter (prefixLinear b n) :=
  sub_center (comp_center projection_center (comp_center (propagation_center b n) projection_center))
    (retained_center b n)

/-- Restriction of the genuine ambient CLM to the closed centered Hilbert space. -/
def restrict (T : Vec →ₗ[ℝ] Vec) (hT : PreservesCenter T) : centered →L[ℝ] centered :=
  ((lift T).comp centered.subtypeL).codRestrict centered (by
    intro a
    change coeff (T (synthesis a.val)) 0 = 0
    apply hT
    have hc := coefficients_synthesis a.val
    exact congrArg (fun v : H => v 0) hc |>.trans a.property)

@[simp] theorem restrict_apply (T : Vec →ₗ[ℝ] Vec) (hT : PreservesCenter T) (a : centered) :
    (restrict T hT a : H) = lift T a := rfl

theorem restrict_norm {T : Vec →ₗ[ℝ] Vec} (hT : PreservesCenter T)
    {r : ℝ} (h : ExactNorm T r) : ‖restrict T hT‖ = r := by
  obtain ⟨hb,f,hc,hu,he⟩ := exactNorm_L2 h
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ h.1
    intro a
    change ‖lift T a.val‖ ≤ r*‖a.val‖
    simpa only [lift_apply,coefficients_norm,synthesis_norm] using hb (synthesis a.val)
  · let a : centered := ⟨coefficients f,hc⟩
    have ha : ‖a‖ = 1 := by change ‖coefficients f‖ = 1; rw [coefficients_norm,hu]
    have hout : ‖restrict T hT a‖ = r := by
      change ‖lift T (coefficients f)‖ = r
      rw [lift_apply,synthesis_coefficients,coefficients_norm,he]
    have hn := ContinuousLinearMap.le_opNorm (restrict T hT) a
    rwa [ha,hout,mul_one] at hn

abbrev centeredP := restrict projectionLinear projection_center
abbrev centeredQ := restrict hiddenLinear hidden_center
abbrev centeredKernel (b : Budget) := restrict (linearKernel b) (kernel_center b)

theorem lift_comp (T U : Vec →ₗ[ℝ] Vec) : lift (T.comp U) = lift T * lift U := by
  ext a
  simp [lift_apply]

theorem restrict_comp (T U : Vec →ₗ[ℝ] Vec) (hT : PreservesCenter T) (hU : PreservesCenter U) :
    restrict (T.comp U) (comp_center hT hU) = restrict T hT * restrict U hU := by
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  change lift (T.comp U) a.val = lift T (lift U a.val)
  rw [lift_comp]; rfl

theorem centered_retained_norm (b : Budget) : ‖centeredP*centeredKernel b*centeredP‖ = b.r := by
  have h := restrict_norm (comp_center (comp_center projection_center (kernel_center b)) projection_center)
    (T := (projectionLinear.comp (linearKernel b)).comp projectionLinear) (retained_norm b)
  rw [restrict_comp _ _ (comp_center projection_center (kernel_center b)) projection_center,
    restrict_comp _ _ projection_center (kernel_center b)] at h
  exact h

theorem centered_hidden_norm (b : Budget) : ‖centeredQ*centeredKernel b*centeredQ‖ = b.s := by
  have h := restrict_norm (comp_center (comp_center hidden_center (kernel_center b)) hidden_center)
    (T := (hiddenLinear.comp (linearKernel b)).comp hiddenLinear) (hidden_norm b)
  rw [restrict_comp _ _ (comp_center hidden_center (kernel_center b)) hidden_center,
    restrict_comp _ _ hidden_center (kernel_center b)] at h
  exact h

theorem centered_leakage_norm (b : Budget) : ‖centeredP*centeredKernel b*centeredQ‖ = b.e := by
  have h := restrict_norm (comp_center (comp_center projection_center (kernel_center b)) hidden_center)
    (T := (projectionLinear.comp (linearKernel b)).comp hiddenLinear) (leakage_norm b)
  rw [restrict_comp _ _ (comp_center projection_center (kernel_center b)) hidden_center,
    restrict_comp _ _ projection_center (kernel_center b)] at h
  exact h

theorem centered_prefix_norm (b : ℕ → Budget) (n : ℕ) :
    ‖restrict (prefixLinear b n) (prefix_center b n)‖ =
      matrixProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r := by
  apply restrict_norm
  have heq : (prefixLinear b n : Vec → Vec) =
      (fun f i => P (propagate b n (P f)) i - retainedProduct b n f i) := by
    funext f i
    change P (propagationLinear b n (P f)) i - retainedLinear b n f i = _
    rw [propagationLinear_apply,retainedLinear_apply]
  rw [heq]
  exact prefix_exact_norm b n

@[simp] theorem lift_projection (a : H) :
    lift projectionLinear a = WithLp.toLp 2 ![0,a 1,0,0] := by
  simp [lift_apply,projectionLinear,coefficients,synthesis,P,coeff_synth]

@[simp] theorem lift_hidden (a : H) :
    lift hiddenLinear a = WithLp.toLp 2 ![0,0,a 2,a 3] := by
  simp [lift_apply,hiddenLinear,coefficients,synthesis,Q,coeff_synth]

@[simp] theorem lift_kernel (b : Budget) (a : H) :
    lift (linearKernel b) a = WithLp.toLp 2 ![a 0,b.r*a 1+b.e*a 2,b.e*a 1+b.s*a 2,d b*a 3] := by
  simp [lift_apply,linearKernel,coefficients,synthesis,action,coeff_synth]

theorem centered_complement : centeredQ = 1-centeredP := by
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  change lift hiddenLinear a.val = a.val-lift projectionLinear a.val
  rw [lift_hidden,lift_projection]
  apply WithLp.ofLp_injective
  have hc : a.val 0 = 0 := a.property
  funext i; fin_cases i <;> simp [hc]

theorem centered_idempotent : centeredP*centeredP=centeredP := by
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  change lift projectionLinear (lift projectionLinear a.val) = lift projectionLinear a.val
  rw [lift_projection,lift_projection]
  rfl

theorem centered_projection_selfAdjoint : IsSelfAdjoint centeredP := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro a c
  change Inner.inner ℝ (lift projectionLinear a.val) c.val =
    Inner.inner ℝ a.val (lift projectionLinear c.val)
  rw [lift_projection,lift_projection]
  simp [PiLp.inner_apply,Fin.sum_univ_succ]

theorem centered_projection_actual : centeredP = centeredP.range.starProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp
    ⟨centered_idempotent,centered_projection_selfAdjoint⟩).choose_spec

theorem centered_kernel_selfAdjoint (b : Budget) : IsSelfAdjoint (centeredKernel b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro a c
  change Inner.inner ℝ (lift (linearKernel b) a.val) c.val =
    Inner.inner ℝ a.val (lift (linearKernel b) c.val)
  rw [lift_kernel,lift_kernel]
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem inner_synthesis (a c : H) :
    Inner.inner ℝ a c = FourState.inner (synthesis a) (synthesis c) := by
  change Inner.inner ℝ a c = FourState.inner (synth (WithLp.ofLp a)) (synth (WithLp.ofLp c))
  rw [inner_synth]
  simp [PiLp.inner_apply,mul_comm]

theorem centered_kernel_psd (b : Budget) (a : centered) :
    0 ≤ Inner.inner ℝ a (centeredKernel b a) := by
  change 0 ≤ Inner.inner ℝ a.val (lift (linearKernel b) a.val)
  rw [inner_synthesis,lift_apply,synthesis_coefficients]
  exact psd b _

theorem full_realization (b : ℕ → Budget) (n : ℕ) (a : centered) :
    (full centeredP (fun j => centeredKernel (b j)) n a : H) =
      coefficients (propagate b n (P (synthesis a.val))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lift (linearKernel (b n)) (full centeredP (fun j => centeredKernel (b j)) n a : H) = _
    rw [ih,lift_apply,synthesis_coefficients]
    rfl

theorem retained_realization (b : ℕ → Budget) (n : ℕ) (a : centered) :
    (retained centeredP (fun j => centeredKernel (b j)) n a : H) =
      coefficients (retainedProduct b n (synthesis a.val)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lift projectionLinear (lift (linearKernel (b n))
      (lift projectionLinear (retained centeredP (fun j => centeredKernel (b j)) n a : H))) = _
    rw [ih]
    simp only [lift_apply,synthesis_coefficients]
    have hret : P (retainedProduct b n (synthesis a.val)) = retainedProduct b n (synthesis a.val) := by
      rw [retained_product_formula]
      simp [P,coeff_synth]
    change coefficients (P (applyKernel (b n) (P (retainedProduct b n (synthesis a.val))))) = _
    rw [hret]
    rfl

theorem prefix_actual (b : ℕ → Budget) (n : ℕ) :
    compressed centeredP (fun j => centeredKernel (b j)) n -
      retained centeredP (fun j => centeredKernel (b j)) n =
      restrict (prefixLinear b n) (prefix_center b n) := by
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  change lift projectionLinear (full centeredP (fun j => centeredKernel (b j)) n a : H) -
    (retained centeredP (fun j => centeredKernel (b j)) n a : H) = lift (prefixLinear b n) a.val
  rw [full_realization,retained_realization,lift_apply,synthesis_coefficients,lift_apply]
  change coefficients (P (propagate b n (P (synthesis a.val)))) -
      coefficients (retainedProduct b n (synthesis a.val)) =
    coefficients (projectionLinear (propagationLinear b n (projectionLinear (synthesis a.val))) -
      retainedLinear b n (synthesis a.val))
  rw [map_sub]
  simp [projectionLinear,propagationLinear_apply,retainedLinear_apply]

theorem actual_prefix_norm (b : ℕ → Budget) (n : ℕ) :
    ‖compressed centeredP (fun j => centeredKernel (b j)) n -
      retained centeredP (fun j => centeredKernel (b j)) n‖ =
      matrixProduct b n 0 0 - ∏ j ∈ Finset.range n,(b j).r := by
  rw [prefix_actual,centered_prefix_norm]

/-- The block extensions vanish on constants; their actual ambient and centered norms agree. -/
theorem ambient_centered_blocks (b : Budget) :
    ‖lift (projectionLinear.comp ((linearKernel b).comp projectionLinear))‖ = ‖centeredP*centeredKernel b*centeredP‖ ∧
    ‖lift (hiddenLinear.comp ((linearKernel b).comp hiddenLinear))‖ = ‖centeredQ*centeredKernel b*centeredQ‖ ∧
    ‖lift (projectionLinear.comp ((linearKernel b).comp hiddenLinear))‖ = ‖centeredP*centeredKernel b*centeredQ‖ := by
  rw [retained_operator_norm,hidden_operator_norm,leakage_operator_norm,
    centered_retained_norm,centered_hidden_norm,centered_leakage_norm]
  exact ⟨rfl,rfl,rfl⟩

theorem ambient_centered_prefix (b : ℕ → Budget) (n : ℕ) :
    ‖lift (prefixLinear b n)‖ = ‖restrict (prefixLinear b n) (prefix_center b n)‖ := by
  rw [prefix_operator_norm,centered_prefix_norm]

theorem blocks_kill_constants (c : ℝ) : P (synth ![c,0,0,0]) = 0 ∧ Q (synth ![c,0,0,0]) = 0 := by
  have hz : synth ![0,0,0,0] = 0 := by funext i; simp [synth]
  simp only [P,Q,coeff_synth]
  exact ⟨hz,hz⟩

end
end QuantitativeClosuresPaper.Enlarged.Completion.FourStateHilbert
