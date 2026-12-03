import B4.Data

/-! Actual finite source gateway, stored module decoder and expression interpreter.
P14 build/evaluation and B3 gating are precedents; no imported theorem is renamed. -/
namespace B4

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error a, .error b =>
      match decEq a b with
      | .isTrue h => .isTrue (congrArg Except.error h)
      | .isFalse h => .isFalse (fun hab => h (Except.error.inj hab))
  | .ok a, .ok b =>
      match decEq a b with
      | .isTrue h => .isTrue (congrArg Except.ok h)
      | .isFalse h => .isFalse (fun hab => h (Except.ok.inj hab))
  | .error _, .ok _ => .isFalse (fun h => nomatch h)
  | .ok _, .error _ => .isFalse (fun h => nomatch h)

structure Declaration where
  permitted : Bool := true
  installed : Bool := true
  release : Nat := 0
  once : Bool := false
  deriving DecidableEq, Repr

structure Environment where
  entry : Slot → Option Declaration

abbrev World := Key → Option Bool

def Eligible (e : Environment) (t : Nat) (u : Mask) (k : Key) : Prop :=
  ∃ s d, resolve k = some s ∧ e.entry s = some d ∧ d.permitted = true ∧
    d.installed = true ∧ d.release ≤ t ∧ (d.once = true → u.get s = false)

structure GateResult where
  fault : Option Fault
  checks : Nat
  deriving DecidableEq, Repr

def gate (e : Environment) (t : Nat) (u : Mask) (k : Key) : GateResult :=
  match resolve k with
  | none => ⟨some .unknownSource,1⟩
  | some s => match e.entry s with
    | none => ⟨some .unknownSource,1⟩
    | some d =>
      if d.permitted = false then ⟨some .sourcePermission,2⟩
      else if d.installed = false then ⟨some .sourceUnavailable,3⟩
      else if t < d.release then ⟨some .unreleased,4⟩
      else if d.once = true ∧ u.get s = true then ⟨some .consumed,5⟩
      else ⟨none,5⟩

theorem gate_success_iff (e : Environment) (t : Nat) (u : Mask) (k : Key) :
    (gate e t u k).fault = none ↔ Eligible e t u k := by
  cases hk : resolve k with
  | none => simp [gate,Eligible,hk]
  | some s =>
    cases hd : e.entry s with
    | none => simp [gate,Eligible,hk,hd]
    | some d =>
      cases hp : d.permitted <;> cases hi : d.installed <;>
      cases ho : d.once <;> cases hu : u.get s <;>
      by_cases ht : t < d.release <;>
      simp_all [gate,Eligible,Nat.not_lt] <;> split <;> simp_all <;> omega

def mark (e : Environment) (u : Mask) (k : Key) : Mask :=
  match resolve k with
  | none => u
  | some s => match e.entry s with
    | none => u
    | some d => if d.once then u.set s else u

theorem mark_extends (e : Environment) (u : Mask) (k : Key) : u.Extends (mark e u k) := by
  cases hk : resolve k with
  | none => simpa [mark,hk] using u.extends_refl
  | some s =>
    cases hd : e.entry s with
    | none => simpa [mark,hk,hd] using u.extends_refl
    | some d =>
      cases ho : d.once
      · simpa [mark,hk,hd,ho] using u.extends_refl
      · simpa [mark,hk,hd,ho] using u.extends_set s

structure Query where
  key : Key
  outcome : Except Fault Bool
  checks : Nat
  consulted : Bool
  deriving DecidableEq, Repr

structure QueryResult where
  outcome : Except Fault Bool
  used : Mask
  work : Nat
  reads : Nat
  event : Query
  deriving DecidableEq, Repr

def query (e : Environment) (w : World) (t : Nat) (u : Mask) (k : Key) : QueryResult :=
  let g := gate e t u k
  match g.fault with
  | some f => ⟨.error f,u,g.checks,0,⟨k,.error f,g.checks,false⟩⟩
  | none => match w k with
    | none => ⟨.error .missingAnswer,u,g.checks+1,1,⟨k,.error .missingAnswer,g.checks,true⟩⟩
    | some b => ⟨.ok b,mark e u k,g.checks+1,1,⟨k,.ok b,g.checks,true⟩⟩

theorem query_no_overread (e : Environment) (w : World) (t : Nat) (u : Mask) (k : Key)
    (h : ¬ Eligible e t u k) : (query e w t u k).reads = 0 := by
  have hg : (gate e t u k).fault ≠ none := by
    intro hf
    exact h ((gate_success_iff e t u k).mp hf)
  cases hf : (gate e t u k).fault with
  | none => exact False.elim (hg hf)
  | some f => simp [query,hf]

theorem query_value (e : Environment) (w : World) (t : Nat) (u : Mask) (k : Key)
    (b : Bool) : (query e w t u k).outcome = .ok b ↔
      Eligible e t u k ∧ w k = some b := by
  cases hg : (gate e t u k).fault with
  | some f =>
    have hn : ¬ Eligible e t u k := by
      intro h; have := (gate_success_iff e t u k).mpr h; simp [hg] at this
    simp [query,hg,hn]
  | none =>
    have he := (gate_success_iff e t u k).mp hg
    cases hw : w k <;> simp [query,hg,he,hw]

theorem query_extends (e : Environment) (w : World) (t : Nat) (u : Mask) (k : Key) :
    u.Extends (query e w t u k).used := by
  cases hg : (gate e t u k).fault with
  | some f => simpa [query,hg] using u.extends_refl
  | none =>
    cases hw : w k with
    | none => simpa [query,hg,hw] using u.extends_refl
    | some b => simpa [query,hg,hw] using mark_extends e u k

inductive Expr where
  | lit (b : Bool) | «public» | ask (k : Key)
  | neg (p : Expr) | xor (p q : Expr)
  deriving DecidableEq, Repr

inductive Tag where
  | lit | «public» | ask | neg | xor
  deriving DecidableEq, Repr

inductive Micro where
  | instruction (tag : Tag)
  | query (q : Query)
  | load (bytes : List Nat) (module : Option Kind) (visits : Nat)
  | prepare (v : Verb)
  | commit (m : Mode)
  deriving DecidableEq, Repr

def Kind.code : Kind → Expr
  | .sensor1 => .ask Slot.sensor1.key
  | .sensor2 => .ask Slot.sensor2.key
  | .inference => .xor .«public» (.ask Slot.premise.key)

/-- Finite module format, not a purported codec for all Expr trees. -/
def decode (b : List Nat) : Option Kind :=
  if b = Kind.sensor1.bytes then some .sensor1
  else if b = Kind.sensor2.bytes then some .sensor2
  else if b = Kind.inference.bytes then some .inference else none

@[simp] theorem decode_bytes (k : Kind) : decode k.bytes = some k := by
  cases k <;> decide

theorem decode_exact (b : List Nat) (k : Kind) : decode b = some k ↔ b = k.bytes := by
  by_cases h1 : b = Kind.sensor1.bytes
  · cases k <;> simp_all [decode,Kind.bytes]
  · by_cases h2 : b = Kind.sensor2.bytes
    · cases k <;> simp_all [decode,Kind.bytes]
    · by_cases h3 : b = Kind.inference.bytes
      · cases k <;> simp_all [decode,Kind.bytes]
      · cases k <;> simp_all [decode]

structure Loaded where
  module : Option Kind
  copy : List Nat
  visits : Nat
  deriving DecidableEq, Repr

/-- This scan constructs the copied list and counts its heads plus the end. -/
def scan : List Nat → List Nat × Nat
  | [] => ([],1)
  | b::bs => let r := scan bs; (b::r.1,r.2+1)

theorem scan_correct (b : List Nat) : scan b = (b,b.length+1) := by
  induction b with
  | nil => rfl
  | cons a b ih => simp [scan,ih,Nat.add_assoc]

def load (b : List Nat) : Loaded :=
  let r := scan b
  ⟨decode r.1,r.1,r.2⟩

theorem load_exact (b : List Nat) : load b = ⟨decode b,b,b.length+1⟩ := by simp [load,scan_correct]

structure EvalResult where
  outcome : Except Fault Bool
  used : Mask
  work : Nat
  reads : Nat
  trace : List Micro
  deriving DecidableEq, Repr

def bump (tag : Tag) (r : EvalResult) : EvalResult :=
  {r with work:=r.work+1, trace:=.instruction tag::r.trace}

def eval (e : Environment) (w : World) (t : Nat) (u : Bool) (used : Mask) : Expr → EvalResult
  | .lit b => ⟨.ok b,used,1,0,[.instruction .lit]⟩
  | .«public» => ⟨.ok u,used,1,0,[.instruction .«public»]⟩
  | .ask k =>
    let r := query e w t used k
    ⟨r.outcome,r.used,r.work+1,r.reads,[.instruction .ask,.query r.event]⟩
  | .neg p =>
    let r := eval e w t u used p
    bump .neg {r with outcome:=r.outcome.map Bool.not}
  | .xor p q =>
    let a := eval e w t u used p
    match a.outcome with
    | .error f => bump .xor a
    | .ok x =>
      let b := eval e w t u a.used q
      ⟨b.outcome.map (fun y => x != y),b.used,1+a.work+b.work,a.reads+b.reads,
        .instruction .xor::(a.trace++b.trace)⟩

/-- Independent unmetered expression semantics; returned consumption is semantic. -/
def denote (e : Environment) (w : World) (t : Nat) (u : Bool) (used : Mask) :
    Expr → Except Fault Bool × Mask
  | .lit b => (.ok b,used)
  | .«public» => (.ok u,used)
  | .ask k => ((query e w t used k).outcome,(query e w t used k).used)
  | .neg p => let a := denote e w t u used p; (a.1.map Bool.not,a.2)
  | .xor p q =>
    let a := denote e w t u used p
    match a.1 with
    | .error f => (.error f,a.2)
    | .ok x => let b := denote e w t u a.2 q; (b.1.map (fun y => x != y),b.2)

def EvalResult.erase (r : EvalResult) : Except Fault Bool × Mask := (r.outcome,r.used)

theorem eval_denote (e : Environment) (w : World) (t : Nat) (u : Bool)
    (p : Expr) (used : Mask) : (eval e w t u used p).erase = denote e w t u used p := by
  induction p generalizing used with
  | lit b => rfl
  | «public» => rfl
  | ask k => rfl
  | neg p ih =>
    have h := ih used
    simp only [EvalResult.erase] at h
    simp only [eval,denote,bump,EvalResult.erase]
    rw [← h]
  | xor p q ihp ihq =>
    have h := ihp used
    simp only [EvalResult.erase] at h
    simp only [eval,denote]
    rw [← h]
    cases hx : (eval e w t u used p).outcome with
    | error f => simp [hx,EvalResult.erase,bump]
    | ok x =>
      have g := ihq (eval e w t u used p).used
      simp only [EvalResult.erase] at g
      simp [hx,EvalResult.erase,← g]

theorem eval_extends (e : Environment) (w : World) (t : Nat) (u : Bool)
    (p : Expr) (used : Mask) : used.Extends (eval e w t u used p).used := by
  induction p generalizing used with
  | lit b => exact used.extends_refl
  | «public» => exact used.extends_refl
  | ask k => exact query_extends e w t used k
  | neg p ih => exact ih used
  | xor p q ihp ihq =>
    cases hx : (eval e w t u used p).outcome with
    | error f => simpa [eval,hx,bump] using ihp used
    | ok x => simpa [eval,hx] using Mask.extends_trans (ihp used) (ihq (eval e w t u used p).used)

def AllReleased (e : Environment) : Prop := ∀ s d, e.entry s = some d → d.release = 0

theorem gate_stationary (e : Environment) (h : AllReleased e) (t : Nat) (u : Mask) (k : Key) :
    gate e t u k = gate e 0 u k := by
  cases hk : resolve k with
  | none => simp [gate,hk]
  | some s =>
    cases hd : e.entry s with
    | none => simp [gate,hk,hd]
    | some d => simp [gate,hk,hd,h s d hd]

theorem query_stationary (e : Environment) (h : AllReleased e) (w : World)
    (t : Nat) (u : Mask) (k : Key) : query e w t u k = query e w 0 u k := by
  simp only [query,gate_stationary e h t]

theorem eval_stationary (e : Environment) (h : AllReleased e) (w : World)
    (t : Nat) (u : Bool) (p : Expr) (used : Mask) : eval e w t u used p = eval e w 0 u used p := by
  induction p generalizing used with
  | lit b => rfl
  | «public» => rfl
  | ask k => simp [eval,query_stationary e h w t]
  | neg p ih => simp [eval,ih]
  | xor p q ihp ihq => simp [eval,ihp,ihq]

end B4
