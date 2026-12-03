import B3.Availability

/-! Online folds only hand the current event to the implementation. Full event
history, future input, and proof-only audit output are not implementation inputs.
Fixed-code/base and equal supplied initial information are explicit hypotheses. -/
namespace B3.Online
open Access
variable {A I C E O : Type}
variable {env : Environment} {world a b : World} {time : Nat}

structure Code (A I C E O : Type) where
  setup : I → Program (A × C)
  next : A → C → E → Program (Outcome C O)

structure Session (A C O : Type) where
  artifact : A
  state : C
  used : Used
  outputs : List O
  queries : List Query
  stop : Option Fault
  processed : Nat

/-- Setup returns the artifact and initial state actually obtained by the gateway. -/
def «initialize» (env : Environment) (world : World) (time : Nat)
    (code : Code A I C E O) (initialInfo : I) : Result (A × C) :=
  eval env world time (code.setup initialInfo) []

theorem setup_replay (code : Code A I C E O) (info : I)
    (h : ReleasedEq env a b time) :
    «initialize» env a time code info = «initialize» env b time code info :=
  eval_replay env a b time (code.setup info) [] h

def start (artifact : A) (state : C) (used : Used) (queries : List Query) : Session A C O :=
  ⟨artifact,state,used,[],queries,none,0⟩

/-- Cumulative outputs/counters are proof and audit outputs: `next` receives only
artifact, working state and one current event, never this Session record. -/
def advance (env : Environment) (world : World) (time : Nat)
    (code : Code A I C E O) (event : E) (s : Session A C O) : Session A C O :=
  match s.stop with
  | some _ => s
  | none =>
    let r := eval env world time (code.next s.artifact s.state event) s.used
    let base := { s with used := r.used, queries := s.queries ++ r.trace,
                         processed := s.processed + 1 }
    match r.value with
    | .error f => { base with stop := some f }
    | .ok (.stop f) => { base with stop := some f }
    | .ok (.ok c o) => { base with state := c, outputs := s.outputs ++ [o] }

def execute (env : Environment) (world : World) (code : Code A I C E O) :
    Nat → Session A C O → List E → Session A C O
  | _, s, [] => s
  | t, s, e :: es => execute env world code (t+1) (advance env world t code e s) es

theorem advance_replay (code : Code A I C E O) (s : Session A C O) (e : E)
    (h : ReleasedEq env a b time) :
    advance env a time code e s = advance env b time code e s := by
  have he := eval_replay env a b time (code.next s.artifact s.state e) s.used h
  unfold advance
  rw [he]

/-- Agreement through a declared horizon is enough; unseen suffix values do not
enter setup, adaptive query decisions, refusal outcomes, or working states. -/
theorem execute_replay (code : Code A I C E O) (s : Session A C O)
    (events : List E) (time horizon : Nat)
    (ht : time + events.length ≤ horizon) (h : ReleasedEq env a b horizon) :
    execute env a code time s events = execute env b code time s events := by
  induction events generalizing time s with
  | nil => rfl
  | cons e es ih =>
    have hnow : time ≤ horizon := by simp only [List.length_cons] at ht; omega
    have hn : time + 1 + es.length ≤ horizon := by simp only [List.length_cons] at ht; omega
    simp only [execute]
    rw [advance_replay code s e (h.mono hnow)]
    exact ih _ _ hn

theorem execute_append (code : Code A I C E O) (s : Session A C O)
    (u v : List E) (time : Nat) :
    execute env world code time s (u ++ v) =
      execute env world code (time + u.length) (execute env world code time s u) v := by
  induction u generalizing time s with
  | nil => simp [execute]
  | cons e u ih =>
    simp only [List.cons_append, execute, List.length_cons]
    rw [ih]
    congr 1 <;> omega

theorem B3_T1_prefix (code : Code A I C E O) (s : Session A C O)
    (u v : List E) (n time : Nat) (hp : u.take n = v.take n)
    (h : ReleasedEq env a b (time+n)) :
    execute env a code time s (u.take n) = execute env b code time s (v.take n) := by
  rw [← hp]
  apply execute_replay code s (u.take n) time (time+n) _ h
  have := List.length_take_le n u
  omega

/-- This is a constructed causal program, not an opaque function of a World. -/
def pureSetup (make : I → A × C) (info : I) : Program (A × C) := .pure (make info)

theorem pure_setup_no_queries (make : I → A × C) (info : I) :
    (eval env world time (pureSetup make info) []).trace = [] := rfl

/-- Same information does not force different representatives to coincide unless
their artifact/setup procedure is also the same; code is fixed in B3_T1_prefix. -/
def ConfigurationCausal (env : Environment) (F : World → Nat → C) : Prop :=
  ∀ a b t, ReleasedEq env a b t → F a t = F b t

theorem execute_stopped (code : Code A I C E O) (s : Session A C O)
    (events : List E) (time : Nat) (f : Fault) (hs : s.stop = some f) :
    execute env world code time s events = s := by
  induction events generalizing time with
  | nil => rfl
  | cons e es ih => simpa [execute, advance, hs] using ih (time+1)

/-- Setup and the first external event share the given boundary time. No launch
can move setup into a later hidden time. A refused setup supplies no session. -/
def launch (env : Environment) (world : World) (time : Nat)
    (code : Code A I C E O) (info : I) (events : List E) : Except Fault (Session A C O) :=
  let r := «initialize» env world time code info
  match r.value with
  | .error f => .error f
  | .ok ac => .ok (execute env world code time (start ac.1 ac.2 r.used r.trace) events)

theorem B3_T1_initialized_prefix (code : Code A I C E O) (info : I)
    (u v : List E) (n time : Nat) (hp : u.take n = v.take n)
    (h : ReleasedEq env a b (time+n)) :
    launch env a time code info (u.take n) = launch env b time code info (v.take n) := by
  have hi := setup_replay code info (h.mono (Nat.le_add_right time n))
  unfold launch
  rw [← hi]
  cases hv : («initialize» env a time code info).value with
  | error f => simp [hv]
  | ok ac =>
    simp only [hv]
    exact congrArg Except.ok (B3_T1_prefix code
      (start ac.1 ac.2 («initialize» env a time code info).used
        («initialize» env a time code info).trace) u v n time hp h)

end B3.Online
