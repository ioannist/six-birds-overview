import B4.Instructions

namespace B4

structure Context where
  environment : Environment
  image : Kind → List Nat := Kind.bytes
  regime : Bool := false

structure Attempt where
  live : Live
  outcome : Except Fault Output
  charge : Charge
  micro : List Micro
  deriving DecidableEq, Repr

def Attempt.erase (a : Attempt) : Live × Except Fault Output := (a.live,a.outcome)

def fail (s : Live) (f : Fault) (work reads : Nat) (micro : List Micro) : Attempt :=
  ⟨s,.error f,⟨0,0,work,reads⟩,micro⟩

def succeed (s : Live) (v : Verb) (o : Output) (work reads : Nat) (micro : List Micro) : Attempt :=
  let p := tariff v
  ⟨s,.ok o,⟨p.apparatus,p.authorization,work+1,reads⟩,micro++[.commit s.mode]⟩

def allowedMode (m : Mode) : Verb → Bool
  | .install _ => decide (m = .base)
  | .decide => (modeKind m).isSome
  | .rollback => decide (m = .goal)

def preflight (c : Context) (s : Live) (r : Request) : Option Fault :=
  if r.regime ≠ s.regime ∨ s.regime ≠ c.regime then some .regime
  else if r.expected ≠ s.mode then some .stalePackage
  else if ¬ s.WellFormed then some .invalidState
  else if allowedMode s.mode r.verb = false then some .domain
  else if s.authority.allows r.verb = false then some .authority
  else match s.credit with
    | none => none
    | some b => if (tariff r.verb).Fits b then none else some .balance

def body (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb) : Attempt :=
  let first := [.prepare v]
  match v with
  | .install k =>
    let l := load (c.image k)
    let micro := first++[.load l.copy l.module l.visits]
    if l.module = some k then
      succeed (s.install k l.copy) v (.ack v) (1+l.visits) 0 micro
    else fail s .badCode (1+l.visits) 0 micro
  | .rollback => succeed s.rollback v (.ack v) 1 0 first
  | .decide => match modeKind s.mode with
    | none => fail s .domain 1 0 first
    | some k =>
      let l := load s.blob
      let micro := first++[.load l.copy l.module l.visits]
      if l.module ≠ some k then fail s .badCode (1+l.visits) 0 micro
      else
        let a := eval c.environment w t s.«public» s.consumed k.code
        let micro := micro++a.trace
        match a.outcome with
        | .error f => fail {s with consumed:=a.used} f (1+l.visits+a.work) a.reads micro
        | .ok b => succeed (s.finish b a.used) v (.bit b) (1+l.visits+a.work) a.reads micro

def attempt (c : Context) (w : World) (t : Nat) (s : Live) (r : Request) : Attempt :=
  match preflight c s r with
  | some f => fail s f 1 0 [.prepare r.verb]
  | none => body c w t s r.verb

/-- Pure package semantics: explicit partial transitions, not the metered evaluator. -/
def meaningBody (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb) :
    Live × Except Fault Output :=
  match v with
  | .install k =>
    if decode (c.image k) = some k then (s.install k (c.image k),.ok (.ack v))
    else (s,.error .badCode)
  | .rollback => (s.rollback,.ok (.ack v))
  | .decide => match modeKind s.mode with
    | none => (s,.error .domain)
    | some k =>
      if decode s.blob ≠ some k then (s,.error .badCode)
      else
        let a := denote c.environment w t s.«public» s.consumed k.code
        match a.1 with
        | .error f => ({s with consumed:=a.2},.error f)
        | .ok b => (s.finish b a.2,.ok (.bit b))

def meaning (c : Context) (w : World) (t : Nat) (s : Live) (r : Request) :
    Live × Except Fault Output :=
  match preflight c s r with
  | some f => (s,.error f)
  | none => meaningBody c w t s r.verb

theorem body_sound (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb) :
    (body c w t s v).erase = meaningBody c w t s v := by
  cases v with
  | install k =>
    simp only [body,meaningBody,load_exact]
    split <;> rfl
  | rollback => rfl
  | decide =>
    cases hk : modeKind s.mode with
    | none => simp [body,meaningBody,hk,fail,Attempt.erase]
    | some k =>
      have he := eval_denote c.environment w t s.«public» k.code s.consumed
      simp only [EvalResult.erase] at he
      simp only [body,meaningBody,hk,load_exact]
      split
      · rfl
      · rw [← he]
        cases hr : (eval c.environment w t s.«public» s.consumed k.code).outcome <;>
          simp [hr,fail,succeed,Attempt.erase]

/-- B4-T1.local: the actual interpreter realizes the independently given partial meaning. -/
theorem B4_T1_local (c : Context) (w : World) (t : Nat) (s : Live) (r : Request) :
    (attempt c w t s r).erase = meaning c w t s r := by
  cases hp : preflight c s r with
  | some f => simp [attempt,meaning,hp,fail,Attempt.erase]
  | none => simpa [attempt,meaning,hp] using body_sound c w t s r.verb

theorem body_wf (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb)
    (hs : s.WellFormed) : (body c w t s v).live.WellFormed := by
  cases v with
  | install k =>
    simp only [body,load_exact]
    split
    · rename_i h
      have hb := (decode_exact (c.image k) k).mp h
      simpa [succeed,hb] using s.install_wf k
    · simpa [fail] using hs
  | rollback => exact s.rollback_wf
  | decide =>
    cases hk : modeKind s.mode with
    | none => simpa [body,hk,fail] using hs
    | some k =>
      simp only [body,hk,load_exact]
      split
      · simpa [fail] using hs
      · cases he : (eval c.environment w t s.«public» s.consumed k.code).outcome with
        | error f => simpa [he,fail] using s.used_wf (eval c.environment w t s.«public» s.consumed k.code).used hs
        | ok b => simpa [he,succeed] using s.finish_wf b (eval c.environment w t s.«public» s.consumed k.code).used

theorem B4_T1_invariant (c : Context) (w : World) (t : Nat) (s : Live) (r : Request)
    (hs : s.WellFormed) : (attempt c w t s r).live.WellFormed := by
  cases hp : preflight c s r with
  | some f => simpa [attempt,hp,fail] using hs
  | none => simpa [attempt,hp] using body_wf c w t s r.verb hs

theorem body_consumed (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb) :
    s.consumed.Extends (body c w t s v).live.consumed := by
  cases v with
  | install k => simp only [body,load_exact]; split <;> exact s.consumed.extends_refl
  | rollback => exact s.consumed.extends_refl
  | decide =>
    cases hk : modeKind s.mode with
    | none => simpa [body,hk,fail] using s.consumed.extends_refl
    | some k =>
      simp only [body,hk,load_exact]
      split
      · exact s.consumed.extends_refl
      · have h := eval_extends c.environment w t s.«public» k.code s.consumed
        cases he : (eval c.environment w t s.«public» s.consumed k.code).outcome <;>
          simpa [he,succeed,fail,Live.finish] using h

theorem B4_T1_consumed (c : Context) (w : World) (t : Nat) (s : Live) (r : Request) :
    s.consumed.Extends (attempt c w t s r).live.consumed := by
  cases hp : preflight c s r with
  | some f => simpa [attempt,hp,fail] using s.consumed.extends_refl
  | none => simpa [attempt,hp] using body_consumed c w t s r.verb

theorem body_credit_none (c : Context) (w : World) (t : Nat) (s : Live) (v : Verb)
    (h : s.credit = none) : (body c w t s v).live.credit = none := by
  cases v with
  | install k =>
    simp only [body,load_exact]; split <;> simp [succeed,fail,Live.install,Live.debit,h]
  | rollback => simp [body,succeed,Live.rollback,Live.debit,h]
  | decide =>
    cases hk : modeKind s.mode with
    | none => simp [body,hk,fail,h]
    | some k =>
      simp only [body,hk,load_exact]; split
      · simp [fail,h]
      · cases he : (eval c.environment w t s.«public» s.consumed k.code).outcome <;>
          simp [he,fail,succeed,Live.finish,Live.debit,h]

theorem attempt_credit_none (c : Context) (w : World) (t : Nat) (s : Live) (r : Request)
    (h : s.credit = none) : (attempt c w t s r).live.credit = none := by
  cases hp : preflight c s r with
  | some f => simpa [attempt,hp,fail] using h
  | none => simpa [attempt,hp] using body_credit_none c w t s r.verb h

theorem body_stationary (c : Context) (h : AllReleased c.environment) (w : World)
    (t : Nat) (s : Live) (v : Verb) : body c w t s v = body c w 0 s v := by
  cases v with
  | install k => rfl
  | rollback => rfl
  | decide => simp [body,eval_stationary c.environment h w t]

/-- Includes faults, meters and the whole unstamped microtrace. -/
theorem B4_T1_stationary (c : Context) (h : AllReleased c.environment) (w : World)
    (t : Nat) (s : Live) (r : Request) : attempt c w t s r = attempt c w 0 s r := by
  cases hp : preflight c s r with
  | some f => simp [attempt,hp]
  | none => simpa [attempt,hp] using body_stationary c h w t s r.verb

end B4
