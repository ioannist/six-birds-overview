import SelfCarried.General.Kernel
import C2.Control.Kernel
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T4.2(b): the explicit finite product of remaining-lifetime ranges. -/
abbrev Operational.BState (O : Operational C R) :=
  ∀ c : C, Fin (O.lifetime c + 1)

def Operational.BState.toState (O : Operational C R)
    (s : O.BState) : State C := fun c => s c

def Operational.BState.ofState (O : Operational C R)
    (s : State C) (hs : O.Bounded s) : O.BState :=
  fun c => ⟨s c, by have hc := hs c; omega⟩

theorem Operational.BState.toState_ofState (O : Operational C R)
    (s : State C) (hs : O.Bounded s) :
    Operational.BState.toState O (Operational.BState.ofState O s hs) = s := by
  funext c
  rfl

theorem Operational.BState.bounded (O : Operational C R)
    (s : O.BState) : O.Bounded (Operational.BState.toState O s) := by
  intro c
  have hc := (s c).isLt
  change (s c).val ≤ O.lifetime c
  omega

noncomputable def Operational.boundedCarrier (O : Operational C R) :
    TypedWhy.FiniteCarrier O.BState := by
  classical
  let e := Fintype.equivFin O.BState
  exact { size := Fintype.card O.BState
          decode := e.symm
          encode := e
          decode_encode := e.symm_apply_apply
          encode_decode := e.apply_symm_apply }

/-- The bounded successor under one positional policy. -/
def Operational.BState.policyNext (O : Operational C R)
    (π : PositionalPolicy O) (s : O.BState) : O.BState :=
  Operational.BState.ofState O
    (O.step (Operational.BState.toState O s)
      (π.choose (Operational.BState.toState O s)) ∅)
    (O.step_bounded (Operational.BState.toState O s)
      (Operational.BState.bounded O s) _ _)

/-- D1-T4.2(b): C2 system with one policy move and one successor. -/
noncomputable def Operational.policySystem (O : Operational C R)
    (T : Finset C) (π : PositionalPolicy O) :
    C2.Control.System O.BState (Finset R) where
  states := O.boundedCarrier
  safe := fun s => decide (T ⊆ O.present (Operational.BState.toState O s))
  moves := fun s => [π.choose (Operational.BState.toState O s)]
  post := fun s _ => [Operational.BState.policyNext O π s]

/-- Infinite safety of the deterministic bounded policy trajectory. -/
def Operational.PolicySafeForever (O : Operational C R)
    (T : Finset C) (π : PositionalPolicy O) (s : O.BState) : Prop :=
  ∀ n, T ⊆ O.present (Operational.BState.toState O
    (((Operational.BState.policyNext O π)^[n]) s))

/-- C2's kernel implies safety at every later policy step. -/
theorem Operational.policySystem_kernel_safe_forever (O : Operational C R)
    (T : Finset C) (π : PositionalPolicy O) (s : O.BState)
    (hk : C2.Control.kernel (O.policySystem T π) s = true) :
    O.PolicySafeForever T π s := by
  intro n
  induction n generalizing s with
  | zero =>
      have hs := C2.Control.C2_T3_kernel_safe (O.policySystem T π) s hk
      simpa [Operational.policySystem] using hs
  | succ n ih =>
      have hpre := (C2.Control.C2_T3_kernel_fixed (O.policySystem T π) s).mp hk
      have hnext : C2.Control.kernel (O.policySystem T π)
          (Operational.BState.policyNext O π s) = true := by
        exact (hpre.2.2 (π.choose (Operational.BState.toState O s))
          (by simp [Operational.policySystem])).2
          _ (by simp [Operational.policySystem])
      have := ih (Operational.BState.policyNext O π s) hnext
      simpa [Operational.PolicySafeForever, Function.iterate_succ_apply] using this

/-- Infinite policy safety is postfixed for the singleton-move C2 system. -/
theorem Operational.policySafeForever_postfixed (O : Operational C R)
    (T : Finset C) (π : PositionalPolicy O) :
    C2.Control.Postfixed (O.policySystem T π)
      (O.PolicySafeForever T π) := by
  intro s hs
  refine ⟨?_, ?_, ?_⟩
  · simpa [Operational.policySystem] using hs 0
  · simp [Operational.policySystem]
  · intro m hm
    have hmove : m = π.choose (Operational.BState.toState O s) := by
      simpa [Operational.policySystem] using hm
    subst m
    constructor
    · simp [Operational.policySystem]
    · intro u hu
      have hu' : u = Operational.BState.policyNext O π s := by
        simpa [Operational.policySystem] using hu
      subst u
      intro n
      have h := hs (n+1)
      simpa [Operational.PolicySafeForever, Function.iterate_succ_apply] using h

/-- D1-T4.2(b): C2 kernel membership is exactly policy safety forever. -/
theorem Operational.policySystem_kernel_iff (O : Operational C R)
    (T : Finset C) (π : PositionalPolicy O) (s : O.BState) :
    C2.Control.kernel (O.policySystem T π) s = true ↔
      O.PolicySafeForever T π s := by
  constructor
  · exact O.policySystem_kernel_safe_forever T π s
  · exact C2.Control.C2_T3_kernel_greatest (O.policySystem T π)
      (O.PolicySafeForever T π) (O.policySafeForever_postfixed T π) s

theorem Operational.BState.policyNext_toState (O : Operational C R)
    (π : PositionalPolicy O) (s : O.BState) :
    Operational.BState.toState O (Operational.BState.policyNext O π s) =
      O.step (Operational.BState.toState O s)
        (π.choose (Operational.BState.toState O s)) ∅ := by
  exact Operational.BState.toState_ofState O _ _

/-- Every singleton-policy C2 kernel is contained in D1's
existential kernel. -/
theorem Operational.policyKernel_subset_existential (O : Operational C R)
    (T : Finset C) (π : PositionalPolicy O) (s : O.BState)
    (hk : C2.Control.kernel (O.policySystem T π) s = true) :
    Operational.BState.toState O s ∈ O.ExistentialKernel T := by
  let V : Set (State C) :=
    {u | ∃ b : O.BState,
      Operational.BState.toState O b = u ∧ O.PolicySafeForever T π b}
  have hsafe := (O.policySystem_kernel_iff T π s).mp hk
  refine ⟨V, ⟨s, rfl, hsafe⟩, ?_, ?_, ?_⟩
  · rintro u ⟨b, rfl, _⟩
    exact Operational.BState.bounded O b
  · rintro u ⟨b, rfl, hb⟩
    exact hb 0
  · rintro u ⟨b, rfl, hb⟩
    refine ⟨π.choose (Operational.BState.toState O b), π.admissible _, ?_⟩
    refine ⟨Operational.BState.policyNext O π b,
      Operational.BState.policyNext_toState O π b, ?_⟩
    intro n
    have hn := hb (n+1)
    simpa [Operational.PolicySafeForever, Function.iterate_succ_apply] using hn

/-- D1's kernel is sustained by one positional strategy, so it belongs
to the corresponding singleton-policy C2 kernel. -/
theorem Operational.existential_subset_policyKernel (O : Operational C R)
    (T : Finset C) (s : O.BState)
    (hs : Operational.BState.toState O s ∈ O.ExistentialKernel T) :
    C2.Control.kernel (O.policySystem T (O.kernelPolicy T)) s = true := by
  apply (O.policySystem_kernel_iff T (O.kernelPolicy T) s).mpr
  intro n
  have hstay : ∀ n (b : O.BState),
      Operational.BState.toState O b ∈ O.ExistentialKernel T →
      Operational.BState.toState O
        (((Operational.BState.policyNext O (O.kernelPolicy T))^[n]) b) ∈
          O.ExistentialKernel T := by
    intro m
    induction m with
    | zero => intro b hb; simpa using hb
    | succ m ih =>
        intro b hb
        rw [Function.iterate_succ_apply']
        change Operational.BState.toState O
          (Operational.BState.policyNext O (O.kernelPolicy T)
            (((Operational.BState.policyNext O (O.kernelPolicy T))^[m]) b)) ∈
            O.ExistentialKernel T
        rw [Operational.BState.policyNext_toState]
        exact O.kernelPolicy_stays T (ih b hb)
  exact O.kernel_safe T (hstay n s hs)

/-- D1-T4.2(b): on the bounded finite state space, the existential
kernel is exactly the union of C2 kernels of singleton-move positional
systems. -/
theorem Operational.existentialKernel_eq_union_policyKernels
    (O : Operational C R) (T : Finset C) :
    {s : O.BState | Operational.BState.toState O s ∈ O.ExistentialKernel T} =
      {s : O.BState | ∃ π : PositionalPolicy O,
        C2.Control.kernel (O.policySystem T π) s = true} := by
  ext s
  constructor
  · intro hs
    exact ⟨O.kernelPolicy T, O.existential_subset_policyKernel T s hs⟩
  · rintro ⟨π, hk⟩
    exact O.policyKernel_subset_existential T π s hk

/-- D1-T4.2(c): every bounded state containing `Sstar B` belongs to
the C2 kernel of the maximal-policy system (also for a smaller target). -/
theorem Operational.max_safe_state_C2_kernel (O : Operational C R)
    (hcap : O.capacity = none) (B T : Finset C)
    (hseed : ∀ b ∈ B, O.rules.hPlus B + 1 ≤ O.lifetime b)
    (hT : T ⊆ O.rules.Sstar B)
    (b : O.BState)
    (hb : O.rules.Sstar B ⊆
      O.present (Operational.BState.toState O b)) :
    C2.Control.kernel (O.policySystem T (O.maxPolicy hcap)) b = true := by
  let π := O.maxPolicy hcap
  obtain ⟨_, hstep, _⟩ := O.max_certificate hcap B T hseed hT
  apply (O.policySystem_kernel_iff T π b).mpr
  intro n
  have hiter : ∀ n (z : O.BState),
      O.rules.Sstar B ⊆ O.present (Operational.BState.toState O z) →
      O.rules.Sstar B ⊆ O.present
        (Operational.BState.toState O
          (((Operational.BState.policyNext O π)^[n]) z)) := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ m ih =>
        intro z hz
        rw [Function.iterate_succ_apply']
        change O.rules.Sstar B ⊆ O.present
          (Operational.BState.toState O
            (Operational.BState.policyNext O π
              (((Operational.BState.policyNext O π)^[m]) z)))
        rw [Operational.BState.policyNext_toState]
        exact hstep _ (ih z hz)
  exact hT.trans (hiter n b hb)

/-- D1-T4.2(c), full inclusion on the finite bounded state space. -/
theorem Operational.max_safe_set_subset_C2_kernel (O : Operational C R)
    (hcap : O.capacity = none) (B : Finset C)
    (hseed : ∀ b ∈ B, O.rules.hPlus B + 1 ≤ O.lifetime b) :
    {b : O.BState | O.rules.Sstar B ⊆
      O.present (Operational.BState.toState O b)} ⊆
    {b : O.BState | C2.Control.kernel
      (O.policySystem (O.rules.Sstar B) (O.maxPolicy hcap)) b = true} := by
  intro b hb
  exact O.max_safe_state_C2_kernel hcap B (O.rules.Sstar B)
    hseed (Finset.Subset.rfl) b hb

/-- The maximal-policy trajectory certificate follows from the full
bounded-state inclusion. -/
theorem Operational.max_certificate_C2_kernel (O : Operational C R)
    (hcap : O.capacity = none) (B T : Finset C)
    (hseed : ∀ b ∈ B, O.rules.hPlus B + 1 ≤ O.lifetime b)
    (hT : T ⊆ O.rules.Sstar B) :
    let π := O.maxPolicy hcap
    let s := O.trajectory B (Contract.empty O) π (O.rules.hPlus B)
    C2.Control.kernel (O.policySystem T π)
      (Operational.BState.ofState O s
        ((O.runOfPolicy B (Contract.empty O) π).bounded (O.rules.hPlus B))) = true := by
  dsimp
  let π := O.maxPolicy hcap
  let s := O.trajectory B (Contract.empty O) π (O.rules.hPlus B)
  let b := Operational.BState.ofState O s
    ((O.runOfPolicy B (Contract.empty O) π).bounded (O.rules.hPlus B))
  have hstart := (O.max_certificate hcap B T hseed hT).1
  have hb : O.rules.Sstar B ⊆ O.present (Operational.BState.toState O b) := by
    rw [Operational.BState.toState_ofState]
    exact hstart
  exact O.max_safe_state_C2_kernel hcap B T hseed hT b hb

end SelfCarried
