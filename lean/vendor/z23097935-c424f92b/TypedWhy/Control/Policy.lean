import TypedWhy.Control.Kernel
namespace TypedWhy
universe u v

/-- Option avoids inventing an action outside the invariant, including empty A. -/
noncomputable def kernelAction {S : Type u} {A : Type v} {C : ControlModel S A}
    {allowed : S → A → Bool} (K : KernelCertificate C allowed) (s : S)
    (hs : K.contains s = true) : {a : A // controlGood C allowed K.contains s a = true} := by
  let witness : ∃ a, controlGood C allowed K.contains s a = true := by
    obtain ⟨_, a, ha⟩ := (K.fixed s).mp hs
    exact ⟨a, (controlGood_spec C allowed K.contains s a).mpr ha⟩
  exact ⟨Classical.choose witness, Classical.choose_spec witness⟩

noncomputable def kernelPolicy {S : Type u} {A : Type v} {C : ControlModel S A}
    {allowed : S → A → Bool} (K : KernelCertificate C allowed) : S → Option A :=
  fun s => if hs : K.contains s = true then some (kernelAction K s hs).val else none

def StationaryInvariant {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (X : S → Prop) (pi : S → Option A) : Prop :=
  ∀ s, X s → C.safe s = true ∧ ∃ a, pi s = some a ∧
    C.enabled s a = true ∧ allowed s a = true ∧ C.successors s a ≠ [] ∧
    ∀ t, t ∈ C.successors s a → X t

def StationaryViable {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (s : S) : Prop :=
  ∃ X pi, X s ∧ StationaryInvariant C allowed X pi

theorem kernelPolicy_invariant {S : Type u} {A : Type v} {C : ControlModel S A}
    {allowed : S → A → Bool} (K : KernelCertificate C allowed) :
    StationaryInvariant C allowed (fun s => K.contains s = true) (kernelPolicy K) := by
  intro s hs
  let a := kernelAction K s hs
  refine ⟨((K.fixed s).mp hs).1,a.val,?_,?_⟩
  · simp [kernelPolicy,hs,a]
  · exact (controlGood_spec C allowed K.contains s a.val).mp a.property

theorem stationaryInvariant_postfixed {S : Type u} {A : Type v} {C : ControlModel S A}
    {allowed : S → A → Bool} {X : S → Prop} {pi : S → Option A}
    (h : StationaryInvariant C allowed X pi) : PostfixedControl C allowed X := by
  intro s hs
  obtain ⟨safe,a,_,ha⟩ := h s hs
  exact ⟨safe,a,ha⟩

theorem kernel_iff_stationary {S : Type u} {A : Type v} {C : ControlModel S A}
    {allowed : S → A → Bool} (K : KernelCertificate C allowed) (s : S) :
    K.contains s = true ↔ StationaryViable C allowed s := by
  constructor
  · intro hs; exact ⟨(fun t => K.contains t = true),kernelPolicy K,hs,kernelPolicy_invariant K⟩
  · rintro ⟨X,pi,hs,hi⟩
    exact K.greatest X (stationaryInvariant_postfixed hi) s hs

theorem TW_T3_viability {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) :
    (∀ s, (computeKernel C allowed).contains s = true ↔
      C.Pre allowed (fun t => (computeKernel C allowed).contains t = true) s) ∧
    (∀ X, PostfixedControl C allowed X → ∀ s, X s → (computeKernel C allowed).contains s = true) ∧
    (∀ s, (computeKernel C allowed).contains s = true ↔ StationaryViable C allowed s) :=
  ⟨(computeKernel C allowed).fixed,(computeKernel C allowed).greatest,
    kernel_iff_stationary (computeKernel C allowed)⟩

theorem allowed_kernel_mono {S : Type u} {A : Type v} (C : ControlModel S A)
    (small big : S → A → Bool) (h : ∀ s a, small s a = true → big s a = true) :
    ∀ s, (computeKernel C small).contains s = true → (computeKernel C big).contains s = true := by
  let K := computeKernel C small
  apply (computeKernel C big).greatest (fun s => K.contains s = true)
  intro s hs
  obtain ⟨safe,a,he,ha,hn,hh⟩ := (K.fixed s).mp hs
  exact ⟨safe,a,he,h s a ha,hn,hh⟩

def ViabilityNeedsAcquisition {S : Type u} {A : Type v} (C : ControlModel S A) (s : S) : Prop :=
  (computeKernel C (fun _ _ => true)).contains s = true ∧
  (computeKernel C C.NoAcquisition).contains s = false

theorem viability_need_iff {S : Type u} {A : Type v} (C : ControlModel S A) (s : S) :
    ViabilityNeedsAcquisition C s ↔
      StationaryViable C (fun _ _ => true) s ∧ ¬ StationaryViable C C.NoAcquisition s := by
  constructor
  · rintro ⟨hall, hfree⟩
    refine ⟨(kernel_iff_stationary (computeKernel C (fun _ _ => true)) s).mp hall, ?_⟩
    intro viable
    have present := (kernel_iff_stationary (computeKernel C C.NoAcquisition) s).mpr viable
    rw [hfree] at present
    cases present
  · rintro ⟨allViable, freeNotViable⟩
    refine ⟨(kernel_iff_stationary (computeKernel C (fun _ _ => true)) s).mpr allViable, ?_⟩
    cases hfree : (computeKernel C C.NoAcquisition).contains s with
    | false => rfl
    | true =>
      exact False.elim (freeNotViable
        ((kernel_iff_stationary (computeKernel C C.NoAcquisition) s).mp hfree))

/-- No action, an unsafe state, or empty successor lists are not persistence. -/
theorem deadlock_not_viable {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (s : S)
    (dead : ∀ a, C.enabled s a = true → C.successors s a = []) :
    ¬ StationaryViable C allowed s := by
  rintro ⟨X,pi,hs,hi⟩
  obtain ⟨_,a,_,he,_,hn,_⟩ := hi s hs
  exact hn (dead a he)

/-- Actual finite traces of the stationary choice, retaining each chosen action. -/
inductive PolicyTrace {S : Type u} {A : Type v} (C : ControlModel S A)
    (pi : S → Option A) : S → S → Type (max u v) where
  | nil (s : S) : PolicyTrace C pi s s
  | step {s t z : S} (a : A) (chosen : pi s = some a)
      (successor : t ∈ C.successors s a) (tail : PolicyTrace C pi t z) : PolicyTrace C pi s z

theorem policyTrace_retains_invariant {S : Type u} {A : Type v}
    {C : ControlModel S A} {allowed : S → A → Bool} {X : S → Prop}
    {pi : S → Option A} (inv : StationaryInvariant C allowed X pi)
    {s t : S} (trace : PolicyTrace C pi s t) : X s → X t := by
  induction trace with
  | nil => intro hs; exact hs
  | step a chosen successor tail ih =>
    intro hs
    obtain ⟨_,b,hb,_,_,_,hnext⟩ := inv _ hs
    have eq : a = b := Option.some.inj (chosen.symm.trans hb)
    subst b
    exact ih (hnext _ successor)

theorem kernel_traces_safe {S : Type u} {A : Type v} {C : ControlModel S A}
    {allowed : S → A → Bool} (K : KernelCertificate C allowed) {s t : S}
    (trace : PolicyTrace C (kernelPolicy K) s t) (hs : K.contains s = true) :
    C.safe t = true := by
  have ht := policyTrace_retains_invariant (kernelPolicy_invariant K) trace hs
  exact ((K.fixed t).mp ht).1

end TypedWhy
