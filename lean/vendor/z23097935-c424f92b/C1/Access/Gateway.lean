import C1.Execution
import C1.Bridge.Span

namespace C1.Access
open C1 Execution Mediation

inductive Record where
  | blocked (key : Key) (tick denominator : Nat)
  | admitted (query : Query)
  deriving DecidableEq, Repr

deriving instance DecidableEq for Except

structure ReadResult where
  value : Except BridgeFault Nat
  used : List Key
  record : Record
  work : Nat
  deriving DecidableEq, Repr

def read (ctx : Context) (allow : List Key) (k : Key) (tick : Nat)
    (used : List Key) (d : Nat) (p : Provider) : ReadResult :=
  if k∈allow then
    let q:=gate ctx k tick used d p
    ⟨match q.fault with
      | some f=>.error (.node f)
      | none=>match q.answer with | some n=>.ok n | none=>.error (.node .missingTicket),
      q.used,.admitted q,1+q.checks⟩
  else ⟨.error .undeclaredAccess,used,.blocked k tick d,1⟩

 def Eligible (ctx : Context) (k : Key) (tick : Nat) (used : List Key) : Prop :=
  ∃ s v, resolve k ctx.sources=(some s,v) ∧ s.permitted=true ∧ s.installed=true ∧
    s.release≤tick ∧ (s.once=false ∨ k∉used)

 theorem C1_T3_blocked (ctx : Context) (allow : List Key) (k : Key) (t : Nat)
    (u : List Key) (d : Nat) (p : Provider) (h : k∉allow) :
    read ctx allow k t u d p=⟨.error .undeclaredAccess,u,.blocked k t d,1⟩ := by
  simp [read,h]

 theorem gate_at_answer (ctx : Context) (k : Key) (t : Nat) (u : List Key) (d : Nat)
    (p q : Provider) (h : p k t=q k t) : gate ctx k t u d p=gate ctx k t u d q := by
  simp only [gate,h]

theorem C1_T3_gate_eligibility (ctx : Context) (k : Key) (t : Nat)
    (u : List Key) (d : Nat) (p : Provider) :
    (gate ctx k t u d p).consulted=true ↔ Eligible ctx k t u := by
  unfold Eligible
  cases hr : resolve k ctx.sources with
  | mk opt v =>
    cases opt with
    | none => simp [gate, hr]
    | some s =>
      cases hp : s.permitted <;> cases hi : s.installed <;> cases ho : s.once <;>
        by_cases ht : t < s.release <;> by_cases hu : k ∈ u <;>
        simp [gate, hr, hp, hi, ho, ht, hu, Nat.le_of_not_gt]

 theorem gate_key (ctx : Context) (k : Key) (t : Nat) (u : List Key) (d : Nat)
    (p : Provider) : (gate ctx k t u d p).key = k := by
  unfold gate
  simp only
  split
  · rfl
  · split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl

 def Compliant (allow : List Key) (r : Record) : Prop :=
  match r with
  | .blocked _ _ _ => True
  | .admitted q => q.consulted=true → q.key∈allow

 theorem C1_T3_read_compliant (ctx : Context) (allow : List Key) (k : Key)
    (t : Nat) (u : List Key) (d : Nat) (p : Provider) :
    Compliant allow (read ctx allow k t u d p).record := by
  by_cases h:k∈allow
  · simp only [read,if_pos h,Compliant]
    intro _
    rw [gate_key]
    exact h
  · simp [read,h,Compliant]

/-- Equality only at released, installed, permitted, allowed answers. No equality
of unreleased/private answers is required, and no randomness independence follows. -/
def ReleasedEq (ctx : Context) (allow : List Key) (horizon : Nat) (p q : Provider) : Prop :=
  ∀ k t s v, k∈allow → t≤horizon → resolve k ctx.sources=(some s,v) →
    s.permitted=true → s.installed=true → s.release≤t → p k t=q k t

 theorem released_mono (ctx : Context) (allow : List Key) (a b : Nat) (p q : Provider)
    (h : ReleasedEq ctx allow b p q) (hab:a≤b) : ReleasedEq ctx allow a p q := by
  intro k t s v hk ht hr hp hi hh
  exact h k t s v hk (Nat.le_trans ht hab) hr hp hi hh

 theorem C1_T3_read_replay (ctx : Context) (allow : List Key) (horizon : Nat)
    (p q : Provider) (h:ReleasedEq ctx allow horizon p q) (t : Nat) (ht:t≤horizon)
    (used : List Key) (k : Key) (d : Nat) :
    read ctx allow k t used d p=read ctx allow k t used d q := by
  by_cases hk:k∈allow
  · have hg : gate ctx k t used d p=gate ctx k t used d q := by
      by_cases hc:(gate ctx k t used d p).consulted=true
      · rcases (C1_T3_gate_eligibility ctx k t used d p).mp hc with ⟨s,v,hs,hp,hi,hr,_⟩
        exact gate_at_answer ctx k t used d p q (h k t s v hk ht hs hp hi hr)
      · exact gate_public_refusal ctx k t used d p q (Bool.eq_false_of_not_eq_true hc)
    simp [read,hk,hg]
  · simp [read,hk]

 theorem consumed_no_read (ctx : Context) (k : Key) (t : Nat) (used : List Key)
    (d : Nat) (p : Provider) (s : Source) (v : Nat)
    (hs:resolve k ctx.sources=(some s,v)) (once:s.once=true) (hu:k∈used) :
    (gate ctx k t used d p).consulted=false := by
  apply Bool.eq_false_of_not_eq_true
  intro hc
  rcases (C1_T3_gate_eligibility ctx k t used d p).mp hc with ⟨s',v',h',_,_,_,fresh⟩
  have he:s'=s := by rw [hs] at h'; cases h'; rfl
  subst s'
  rcases fresh with hf | hn
  · rw [once] at hf; cases hf
  · exact hn hu
end C1.Access
