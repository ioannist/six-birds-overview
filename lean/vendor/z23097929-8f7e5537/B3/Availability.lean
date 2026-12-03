import B3.Semantics
import Lean.Elab.Tactic.Omega

/-! A constructed source gateway and a finite branching access language.
Public metadata are fixed across replay. Secret answers are consulted only
AFTER permission, installation, release, and one-shot checks. -/
namespace B3.Access
variable {A : Type}

structure Key where
  source : Nat
  version : Nat
  deriving DecidableEq, Repr

structure Declaration where
  permission : Nat
  release : Nat
  installed : Bool
  once : Bool
  deriving DecidableEq, Repr

structure Environment where
  catalogue : Key → Option Declaration
  permissions : List Nat

abbrev World := Key → Option Bool
abbrev Used := List Key

def Eligible (env : Environment) (time : Nat) (used : Used) (key : Key) : Prop :=
  ∃ d, env.catalogue key = some d ∧ d.permission ∈ env.permissions ∧
    d.installed = true ∧ d.release ≤ time ∧ (d.once = true → key ∉ used)

def gate (env : Environment) (time : Nat) (used : Used) (key : Key) : Except Fault Unit :=
  match env.catalogue key with
  | none => .error .unknownSource
  | some d =>
    if d.permission ∉ env.permissions then .error .permission
    else if d.installed = false then .error .notInstalled
    else if time < d.release then .error .unreleased
    else if d.once = true ∧ key ∈ used then .error .replayed
    else .ok ()

theorem gate_ok_iff (env : Environment) (time : Nat) (used : Used) (key : Key) :
    gate env time used key = .ok () ↔ Eligible env time used key := by
  cases hd : env.catalogue key with
  | none => simp [gate, Eligible, hd]
  | some d =>
    by_cases hp : d.permission ∈ env.permissions
    · cases hi : d.installed <;> cases ho : d.once <;>
        by_cases ht : d.release ≤ time <;> by_cases hu : key ∈ used <;>
        simp_all [gate, Eligible, Nat.not_lt] <;> split <;> simp_all
    · simp [gate, Eligible, hd, hp]

def gateway (env : Environment) (world : World) (time : Nat)
    (used : Used) (key : Key) : Except Fault Bool :=
  match gate env time used key with
  | .error f => .error f
  | .ok _ => match world key with
    | none => .error .missingAnswer
    | some b => .ok b

theorem gateway_ok_iff (env : Environment) (world : World) (time : Nat)
    (used : Used) (key : Key) (b : Bool) :
    gateway env world time used key = .ok b ↔
      Eligible env time used key ∧ world key = some b := by
  cases hg : gate env time used key with
  | error f =>
    have hn : ¬ Eligible env time used key := by
      intro h
      have := (gate_ok_iff env time used key).mpr h
      simp [hg] at this
    simp [gateway, hg, hn]
  | ok u =>
    cases u
    have he := (gate_ok_iff env time used key).mp hg
    cases hw : world key <;> simp [gateway, hg, he, hw]

def ReleasedEq (env : Environment) (a b : World) (time : Nat) : Prop :=
  ∀ key d, env.catalogue key = some d → d.release ≤ time → a key = b key

theorem ReleasedEq.mono {env : Environment} {a b : World} {t T : Nat}
    (h : ReleasedEq env a b T) (ht : t ≤ T) : ReleasedEq env a b t :=
  fun k d hd hr => h k d hd (Nat.le_trans hr ht)

theorem gateway_replay (env : Environment) (a b : World) (time : Nat)
    (used : Used) (key : Key) (h : ReleasedEq env a b time) :
    gateway env a time used key = gateway env b time used key := by
  cases hg : gate env time used key with
  | error f => simp [gateway, hg]
  | ok u =>
    cases u
    obtain ⟨d, hd, _, _, hr, _⟩ := (gate_ok_iff env time used key).mp hg
    simp [gateway, hg, h key d hd hr]

structure Query where
  time : Nat
  key : Key
  usedBefore : Used
  reply : Except Fault Bool
  deriving DecidableEq, Repr

inductive Program (A : Type) where
  | pure (value : A)
  | ask (key : Key) (whenFalse whenTrue : Program A)

structure Result (A : Type) where
  value : Except Fault A
  used : Used
  trace : List Query
  deriving Repr

def Result.prepend (q : Query) (r : Result A) : Result A :=
  { r with trace := q :: r.trace }

def eval (env : Environment) (world : World) (time : Nat) :
    Program A → Used → Result A
  | .pure a, used => ⟨.ok a, used, []⟩
  | .ask key no yes, used =>
    let reply := gateway env world time used key
    let q : Query := ⟨time, key, used, reply⟩
    match reply with
    | .error f => ⟨.error f, used, [q]⟩
    | .ok false => (eval env world time no (key :: used)).prepend q
    | .ok true => (eval env world time yes (key :: used)).prepend q

/-- Replay includes values, branch decisions, consumed tokens, refusals and trace. -/
theorem eval_replay (env : Environment) (a b : World) (time : Nat)
    (p : Program A) (used : Used) (h : ReleasedEq env a b time) :
    eval env a time p used = eval env b time p used := by
  induction p generalizing used with
  | pure x => rfl
  | ask key no yes ihn ihy =>
    have hg := gateway_replay env a b time used key h
    cases ha : gateway env a time used key with
    | error f => simp [eval, ← hg, ha]
    | ok v => cases v <;> simp [eval, ← hg, ha, ihn, ihy]

def maxQueries : Program A → Nat
  | .pure _ => 0
  | .ask _ no yes => 1 + max (maxQueries no) (maxQueries yes)

theorem trace_bound (env : Environment) (w : World) (time : Nat)
    (p : Program A) (used : Used) : (eval env w time p used).trace.length ≤ maxQueries p := by
  induction p generalizing used with
  | pure a => simp [eval, maxQueries]
  | ask k no yes ihn ihy =>
    cases hg : gateway env w time used k with
    | error f => simp [eval, hg, maxQueries]
    | ok b =>
      cases b
      · have hi := ihn (k :: used)
        have hm := Nat.le_max_left (maxQueries no) (maxQueries yes)
        simp only [eval, hg, Result.prepend, List.length_cons, maxQueries]
        omega
      · have hi := ihy (k :: used)
        have hm := Nat.le_max_right (maxQueries no) (maxQueries yes)
        simp only [eval, hg, Result.prepend, List.length_cons, maxQueries]
        omega

def SoundQuery (env : Environment) (world : World) (q : Query) : Prop :=
  ∀ v, q.reply = .ok v → Eligible env q.time q.usedBefore q.key ∧ world q.key = some v

theorem eval_queries_sound (env : Environment) (w : World) (time : Nat)
    (p : Program A) (used : Used) :
    ∀ q, q ∈ (eval env w time p used).trace → SoundQuery env w q := by
  induction p generalizing used with
  | pure a => simp [eval]
  | ask k no yes ihn ihy =>
    have headSound : SoundQuery env w ⟨time,k,used,gateway env w time used k⟩ := by
      intro v hv
      exact (gateway_ok_iff env w time used k v).mp hv
    cases hg : gateway env w time used k with
    | error f =>
      intro q hq
      have hq' : q = ⟨time,k,used,.error f⟩ := by simpa [eval, hg] using hq
      subst q
      simpa [hg] using headSound
    | ok b =>
      cases b <;> intro q hq
      · have hq' : q = ⟨time,k,used,.ok false⟩ ∨ q ∈ (eval env w time no (k::used)).trace := by
          simpa [eval, hg, Result.prepend] using hq
        rcases hq' with he | ht
        · subst q; simpa [hg] using headSound
        · exact ihn (k::used) q ht
      · have hq' : q = ⟨time,k,used,.ok true⟩ ∨ q ∈ (eval env w time yes (k::used)).trace := by
          simpa [eval, hg, Result.prepend] using hq
        rcases hq' with he | ht
        · subst q; simpa [hg] using headSound
        · exact ihy (k::used) q ht

/-- Concrete release evidence follows from the independently checked gate. -/
theorem successful_query_released (env : Environment) (w : World) (time : Nat)
    (p : Program A) (used : Used) (q : Query) (b : Bool)
    (hq : q ∈ (eval env w time p used).trace) (hr : q.reply = .ok b) :
    ∃ d, env.catalogue q.key = some d ∧ d.release ≤ q.time := by
  obtain ⟨⟨d, hd, _, _, ht, _⟩, _⟩ := eval_queries_sound env w time p used q hq b hr
  exact ⟨d, hd, ht⟩

end B3.Access
