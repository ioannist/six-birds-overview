import C1.Table

/-! Actual local source gateway and row invocation. Sources are supplied; the
uniformity hypothesis belongs to the law, not to the value-returning provider. -/
namespace C1.Execution
open C1

structure Key where
  owner : Nat
  slot : Nat
  version : Nat
  deriving DecidableEq, Repr

structure Source where
  key : Key
  permitted : Bool
  installed : Bool
  release : Nat
  once : Bool
  deriving DecidableEq, Repr

structure Context where
  active : Bool
  executionPermitted : Bool
  sources : List Source

/-- Lookup counts the source records really inspected. -/
def resolve (k : Key) : List Source → Option Source × Nat
  | [] => (none,0)
  | s::ss => if s.key=k then (some s,1) else
      let r := resolve k ss
      (r.1,r.2+1)

structure Query where
  key : Key
  tick : Nat
  denominator : Nat
  consulted : Bool
  answer : Option Nat
  fault : Option Fault
  used : List Key
  checks : Nat
  deriving DecidableEq, Repr

abbrev Provider := Key → Nat → Option Nat

 def gate (ctx : Context) (k : Key) (tick : Nat) (used : List Key) (d : Nat)
    (provider : Provider) : Query :=
  let rs := resolve k ctx.sources
  let base : Query := ⟨k,tick,d,false,none,none,used,rs.2⟩
  match rs.1 with
  | none => {base with fault := some .unknownSource, checks := rs.2+1}
  | some s =>
    if !s.permitted then {base with fault := some .sourceDenied, checks := rs.2+1}
    else if !s.installed then {base with fault := some .providerAbsent, checks := rs.2+2}
    else if tick<s.release then {base with fault := some .unreleased, checks := rs.2+3}
    else if s.once && decide (k∈used) then {base with fault := some .consumed, checks := rs.2+4}
    else
      let answer := provider k tick
      {base with
        consulted := true
        answer := answer
        used := if s.once then used++[k] else used
        checks := rs.2+5
        fault := match answer with
          | none => some .missingTicket
          | some t => if t<d then none else some .invalidTicket}

 theorem gate_public_refusal (ctx : Context) (k : Key) (tick : Nat) (used : List Key)
    (d : Nat) (p q : Provider) (h : (gate ctx k tick used d p).consulted = false) :
    gate ctx k tick used d p = gate ctx k tick used d q := by
  unfold gate at *
  generalize hr : resolve k ctx.sources = r at h ⊢
  rcases r with ⟨rs, visits⟩
  cases rs with
  | none => rfl
  | some s =>
    dsimp only at h ⊢
    by_cases hp : (!s.permitted) = true
    · simp [hp]
    · by_cases hi : (!s.installed) = true
      · simp [hp, hi]
      · by_cases ht : tick < s.release
        · simp [hp, hi, ht]
        · by_cases hu : (s.once && decide (k ∈ used)) = true
          · simp [hp, hi, ht, hu]
          · simp [hp, hi, ht, hu] at h

 theorem gate_success (ctx : Context) (k : Key) (tick : Nat) (used : List Key)
    (d : Nat) (p : Provider) (s : Source) (visits t : Nat)
    (lookup : resolve k ctx.sources = (some s,visits))
    (hp : s.permitted=true) (hi : s.installed=true) (hr : s.release≤tick)
    (hu : s.once=false ∨ k∉used) (ha : p k tick = some t) (ht : t<d) :
    (gate ctx k tick used d p).fault = none ∧
    (gate ctx k tick used d p).answer = some t ∧
    (gate ctx k tick used d p).consulted = true := by
  rcases hu with hu | hu <;> simp [gate,lookup,hp,hi,not_lt.mpr hr,hu,ha,ht]

 theorem consulted_consumes (ctx : Context) (k : Key) (tick : Nat) (used : List Key)
    (d : Nat) (p : Provider) (s : Source) (visits : Nat)
    (lookup : resolve k ctx.sources=(some s,visits)) (once : s.once=true)
    (hc : (gate ctx k tick used d p).consulted=true) :
    (gate ctx k tick used d p).used=used++[k] := by
  by_cases hp : s.permitted=true
  · by_cases hi : s.installed=true
    · by_cases hr : tick<s.release
      · simp [gate,lookup,hp,hi,hr] at hc
      · by_cases hu : k∈used
        · simp [gate,lookup,hp,hi,hr,once,hu] at hc
        · simp [gate,lookup,hp,hi,hr,once,hu]
    · simp [gate,lookup,hp,hi] at hc
  · simp [gate,lookup,hp] at hc

structure LocalResult (n o : Nat) where
  value : Value n o
  postState : Fin n
  used : List Key
  query : Option Query
  work : Nat

/-- Calls the inherited linked-vector lookup and compressed interval selector.
A semantic failure keeps the prestate; any consulted one-shot ticket stays used. -/
def invoke {n i o : Nat} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider) : LocalResult n o :=
  let load := T.rows.probe (address x u)
  let r := load.1
  let query := if Weighted.total r.cells=1 then none else
    some (gate ctx key tick used (Weighted.total r.cells) p)
  let ticket := match query with
    | none => some 0
    | some q => if q.fault.isNone then q.answer else none
  let chosen := match ticket with
    | none => (none,0)
    | some t => selectProbe r.cells t
  let result : Value n o := match query with
    | some q => match q.fault with
      | some f => .inl f
      | none => chosen.1.getD (.inl .invalidTicket)
    | none => chosen.1.getD (.inl .invalidTicket)
  ⟨result,(match result with | .inl _ => x | .inr z => z.1),
    (match query with | none => used | some q => q.used),query,
    2+load.2+chosen.2+(match query with | none => 0 | some q => q.checks)⟩

theorem invoke_unit {n i o} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider)
    (h : Weighted.total (T.row x u).cells=1) :
    (invoke T ctx key x u tick used p).query=none ∧
    (invoke T ctx key x u tick used p).used=used ∧
    (invoke T ctx key x u tick used p).value=
      (Weighted.select (T.row x u).cells 0).getD (.inl .invalidTicket) := by
  change Weighted.total (T.rows.get (address x u)).cells = 1 at h
  simp [invoke,Table.row,h,selectProbe_value]

 theorem invoke_sampled {n i o} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider) (t : Nat)
    (hn : Weighted.total (T.row x u).cells≠1)
    (hf : (gate ctx key tick used (Weighted.total (T.row x u).cells) p).fault=none)
    (ha : (gate ctx key tick used (Weighted.total (T.row x u).cells) p).answer=some t) :
    (invoke T ctx key x u tick used p).value=
      (Weighted.select (T.row x u).cells t).getD (.inl .invalidTicket) := by
  change Weighted.total (T.rows.get (address x u)).cells ≠ 1 at hn
  change (gate ctx key tick used (Weighted.total (T.rows.get (address x u)).cells) p).fault = none at hf
  change (gate ctx key tick used (Weighted.total (T.rows.get (address x u)).cells) p).answer = some t at ha
  simp [invoke,Table.row,hn,hf,ha,selectProbe_value]

 theorem semantic_failure_keeps_state {n i o} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider) (f : Fault)
    (h : (invoke T ctx key x u tick used p).value=.inl f) :
    (invoke T ctx key x u tick used p).postState=x := by
  unfold invoke at h ⊢
  dsimp only at h ⊢
  rw [h]

/-- Authorization is a real preflight, not inferred from a semantic row. -/
def admittedInvoke {n i o} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider) : LocalResult n o :=
  if !ctx.active then ⟨.inl .inactive,x,used,none,2⟩
  else if !ctx.executionPermitted then ⟨.inl .executionDenied,x,used,none,2⟩
  else invoke T ctx key x u tick used p

 theorem active_local (ctx : Context) (ha : ctx.active=true) (he : ctx.executionPermitted=true)
    {n i o} (T : Table n i o) (k : Key) (x : Fin n) (u : Fin i) (t : Nat)
    (used : List Key) (p : Provider) :
    admittedInvoke T ctx k x u t used p = invoke T ctx k x u t used p := by
  simp [admittedInvoke,ha,he]

 theorem admittedInvoke_unit_value {n i o} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider)
    (ha : ctx.active=true) (he : ctx.executionPermitted=true)
    (h : Weighted.total (T.row x u).cells=1) :
    (admittedInvoke T ctx key x u tick used p).value =
      (Weighted.select (T.row x u).cells 0).getD (.inl .invalidTicket) := by
  rw [active_local ctx ha he]
  exact (invoke_unit T ctx key x u tick used p h).2.2

 theorem admittedInvoke_postState {n i o} (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (p : Provider)
    (ha : ctx.active=true) (he : ctx.executionPermitted=true) :
    (admittedInvoke T ctx key x u tick used p).postState =
      match (admittedInvoke T ctx key x u tick used p).value with
      | .inl _ => x | .inr z => z.1 := by
  rw [active_local ctx ha he]
  rfl

end C1.Execution
