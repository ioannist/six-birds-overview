import B3.AcquiredPrefixes

/-! B3-T4. Chronological release alone is insufficient after acquisition.
Worlds may now differ at consumed one-shot keys. The actual gateway cannot
recover those answers. No compiler, decoder or audit-log oracle is supplied. -/
namespace B3.Residual
open Access
variable {A C E O : Type}

/-- All remaining accessible answers agree, at every future time. Declared
one-shot answers already consumed may differ. Undeclared keys are never read. -/
def Sealed (env : Environment) (a b : World) (used : Used) : Prop :=
  ∀ k d, env.catalogue k = some d →
    a k = b k ∨ (d.once = true ∧ k ∈ used)

theorem Sealed.mono {env : Environment} {a b : World} {u v : Used}
    (h : Sealed env a b u) (hu : ∀ k, k ∈ u → k ∈ v) : Sealed env a b v := by
  intro k d hd
  rcases h k d hd with he | ⟨ho,hk⟩
  · exact Or.inl he
  · exact Or.inr ⟨ho,hu k hk⟩

theorem eval_used_extends (env : Environment) (w : World) (t : Nat)
    (p : Program A) (u : Used) : ∀ k, k ∈ u → k ∈ (eval env w t p u).used := by
  induction p generalizing u with
  | pure a => exact fun _ h => h
  | ask key no yes ihn ihy =>
    cases hg : gateway env w t u key with
    | error f => simpa [eval,hg] using (fun k (h : k ∈ u) => h)
    | ok b =>
      cases b
      · intro k hk
        simpa [eval,hg,Result.prepend] using ihn (key::u) k (List.mem_cons_of_mem key hk)
      · intro k hk
        simpa [eval,hg,Result.prepend] using ihy (key::u) k (List.mem_cons_of_mem key hk)

theorem gateway_sealed (env : Environment) (a b : World) (u : Used)
    (h : Sealed env a b u) (t : Nat) (k : Key) :
    gateway env a t u k = gateway env b t u k := by
  cases hg : gate env t u k with
  | error f => simp [gateway,hg]
  | ok v =>
    cases v
    obtain ⟨d,hd,_,_,_,hf⟩ := (gate_ok_iff env t u k).mp hg
    rcases h k d hd with he | ⟨ho,hk⟩
    · simp [gateway,hg,he]
    · exact False.elim (hf ho hk)

/-- Equality is for the full finite evaluation, including attempted queries,
branches, refusals and the consumed-key account, not just a returned bit. -/
theorem B3_T4_eval_sealed (env : Environment) (a b : World) (t : Nat)
    (p : Program A) (u : Used) (h : Sealed env a b u) :
    eval env a t p u = eval env b t p u := by
  induction p generalizing u with
  | pure x => rfl
  | ask k no yes ihn ihy =>
    have hg := gateway_sealed env a b u h t k
    have hs : Sealed env a b (k::u) := h.mono (fun _ hu => List.mem_cons_of_mem k hu)
    cases ha : gateway env a t u k with
    | error f => simp [eval,←hg,ha]
    | ok v => cases v <;> simp [eval,←hg,ha,ihn (k::u) hs,ihy (k::u) hs]

/-- Artifact, code parameters and every readable auxiliary store belong in C.
The program is fixed across worlds and receives no history argument. -/
theorem B3_T4_future_replay (env : Environment) (a b : World)
    (p : C → E → Program (Outcome C O)) (c : C) (u : Used) (t : Nat)
    (h : Sealed env a b u) (events : List E) :
    run (gatedStep env a p) (c,u,t) events =
      run (gatedStep env b p) (c,u,t) events := by
  induction events generalizing c u t with
  | nil => rfl
  | cons e es ih =>
    have he := B3_T4_eval_sealed env a b t (p c e) u h
    have hu := eval_used_extends env a t (p c e) u
    have hn : Sealed env a b (eval env a t (p c e) u).used := h.mono hu
    cases hv : (eval env a t (p c e) u).value with
    | error f => simp [run,gatedStep,←he,hv]
    | ok o =>
      cases o with
      | stop f => simp [run,gatedStep,←he,hv]
      | ok next out =>
        have hi := ih next (eval env a t (p c e) u).used (t+1) hn
        simp [run,gatedStep,←he,hv]
        exact ⟨congrArg Run.state hi, congrArg Run.outputs hi,
          congrArg Run.stop hi, congrArg Run.processed hi⟩

/-- Actual source-boundary configurations used in the lower bound. -/
abbrev Config (C : Type) := C × Used × Nat

/-- Stored observations are a sublanguage of the unchanged broad
ObservableFaithful predicate; no injectivity is assumed here. -/
structure ReadCandidate (n : Nat) (C : Type) where
  program : C → Growing.Event → Program (Outcome C Growing.Output)
  endpoint : Ports.Vec n → Config C

def answers (x : Ports.Vec n) (i : Nat) : Bool :=
  if hi : i < n then Ports.read x ⟨i,hi⟩ else false

def worldOf (x : Ports.Vec n) : World := AcquiredPrefixes.world (answers x)

def OnePass (c : ReadCandidate n C) : Prop :=
  ∀ x (i : Fin n), AcquiredPrefixes.key i.val ∈ (c.endpoint x).2.1

def ReadFaithful (c : ReadCandidate n C) : Prop :=
  ∀ x (i : Fin n),
    let r := run (gatedStep AcquiredPrefixes.environment (worldOf x) c.program)
      (c.endpoint x) [.read n i.val]
    r.outputs = [.bit (Ports.read x i)] ∧ r.stop = none

theorem history_worlds_sealed (x y : Ports.Vec n) (u : Used)
    (hu : ∀ i : Fin n, AcquiredPrefixes.key i.val ∈ u) :
    Sealed AcquiredPrefixes.environment (worldOf x) (worldOf y) u := by
  intro k d hd
  by_cases hv : k.version = 1
  · have hd' : d = ⟨0,k.source,true,true⟩ := by
      simpa [AcquiredPrefixes.environment,hv] using hd.symm
    subst d
    by_cases hn : k.source < n
    · right
      have hk : AcquiredPrefixes.key k.source = k := by
        cases k with
        | mk s v => simp_all [AcquiredPrefixes.key]
      exact ⟨rfl, hk ▸ hu ⟨k.source,hn⟩⟩
    · left; simp [worldOf,AcquiredPrefixes.world,answers,hn]
  · simp [AcquiredPrefixes.environment,hv] at hd

/-- A full faithful flattening supplies this necessary read-only sub-contract. -/
theorem faithful_implies_reads (c : ReadCandidate n C)
    (hf : ∀ x, ObservableFaithful
      (Acquisition.sourceMachine AcquiredPrefixes.environment (worldOf x))
      (gatedStep AcquiredPrefixes.environment (worldOf x) c.program)
      (⟨n,x⟩,AcquiredPrefixes.usedBefore n,n) (c.endpoint x)) :
    ReadFaithful c := by
  intro x i
  have hh := hf x [.read n i.val]
  have ho := congrArg View.outputs hh
  have hs := congrArg View.stop hh
  have hi := i.isLt
  constructor
  · simpa [run,Run.view,Acquisition.sourceMachine,gatedStep,
      Acquisition.sourceProgram,eval,hi] using ho.symm
  · simpa [run,Run.view,Acquisition.sourceMachine,gatedStep,
      Acquisition.sourceProgram,eval,hi] using hs.symm

/-- The actual kernel of an endpoint must refine the required future-test
kernel. The future environment is proved residual-independent by the gateway. -/
theorem B3_T4_read_kernel (c : ReadCandidate n C) (hc : OnePass c)
    (hf : ReadFaithful c) (x y : Ports.Vec n) (he : c.endpoint x = c.endpoint y)
    (i : Fin n) : Ports.read x i = Ports.read y i := by
  rcases hx : c.endpoint x with ⟨v,u,t⟩
  have hy : c.endpoint y = (v,u,t) := he.symm.trans hx
  have hseal := history_worlds_sealed x y u (by simpa [hx] using hc x)
  have hr := B3_T4_future_replay AcquiredPrefixes.environment
    (worldOf x) (worldOf y) c.program v u t hseal [.read n i.val]
  have hxo := (hf x i).1
  have hyo := (hf y i).1
  rw [hx] at hxo
  rw [hy] at hyo
  have hout := congrArg Run.outputs hr
  rw [hxo,hyo] at hout
  simpa using hout

end B3.Residual
