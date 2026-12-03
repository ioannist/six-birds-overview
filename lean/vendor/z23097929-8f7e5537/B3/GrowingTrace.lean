import B3.HostCost

/-! Actual source/history accounting and installation-horizon restrictions.
Historical snapshots are write-only outputs of these producers, never inputs
of Growing.program. This is not Phase 4's evidence normalizer. -/
namespace B3.GrowingTrace
open Access Growing Acquisition

structure Entry where
  time : Nat
  event : Event
  before : Buffer
  after : Buffer
  usedBefore : Used
  usedAfter : Used
  queries : List Query
  stop : Option Fault
  cellCharge : Nat

/-- A journal entry is extracted from the same deterministic event evaluation.
The executable mirror evaluates the event once and records that returned value. -/
def entry (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (e : Event) : Entry :=
  let r := eval env w t (program s.state e) s.used
  let after := Online.advance env w t hostCode e s
  ⟨t,e,s.state,after.state,s.used,after.used,r.trace,after.stop,GrowingCost.cells s.state e⟩

def produce (env : Environment) (w : World) :
    Nat → Online.Session Unit Buffer Output → List Event →
      Online.Session Unit Buffer Output × List Entry
  | _, s, [] => (s,[])
  | t, s, e::es => match s.stop with
    | some _ => (s,[])
    | none =>
      let next := Online.advance env w t hostCode e s
      let tail := produce env w (t+1) next es
      (tail.1, entry env w t s e :: tail.2)

theorem producer_erasure (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    (produce env w t s es).1 = Online.execute env w hostCode t s es := by
  induction es generalizing t s with
  | nil => rfl
  | cons e es ih =>
    cases hf : s.stop with
    | some f => simp [produce,hf,Online.execute_stopped hostCode s (e::es) t f hf]
    | none => simp [produce,hf,Online.execute,ih]

def attach (prior : List Entry) (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :=
  prior ++ (produce env w t s es).2

theorem history_prefix (prior : List Entry) (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    ∃ added, attach prior env w t s es = prior ++ added := ⟨_,rfl⟩

theorem entry_query_sound (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (e : Event) (q : Query)
    (h : q ∈ (entry env w t s e).queries) : SoundQuery env w q :=
  eval_queries_sound env w t (program s.state e) s.used q h

theorem entry_query_bound (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (e : Event) :
    (entry env w t s e).queries.length ≤ 1 :=
  Nat.le_trans (trace_bound env w t (program s.state e) s.used) (at_most_one_query s.state e)

/-- A repeat is forbidden only under the declared one-shot policy. -/
theorem consumed_key_not_eligible (env : Environment) (t : Nat) (u : Used)
    (k : Key) (d : Declaration) (hd : env.catalogue k = some d)
    (ho : d.once = true) (hu : k ∈ u) : ¬ Eligible env t u k := by
  rintro ⟨d',hd',_,_,_,hr⟩
  have he : d' = d := Option.some.inj (hd'.symm.trans hd)
  subst d'
  exact hr ho hu

theorem source_installed (env : Environment) (w : World) (t : Nat)
    (xs : Buffer) (u : Used) (k : Key) (b : Bool)
    (h : gateway env w t u k = .ok b) :
    (eval env w t (program xs (.install xs.length k)) u).value =
        .ok (.ok (b::xs) (.installed xs.length)) ∧
    (eval env w t (program xs (.install xs.length k)) u).used = k::u ∧
    Eligible env t u k ∧ w k = some b := by
  have hg := (gateway_ok_iff env w t u k b).mp h
  cases b <;> simp [program,scan_eq,eval,h,Result.prepend,hg]

/-- Stop at the first successful installation boundary >= N, or at a true
fault/exhaustion. The boundary suspension is NOT a semantic failure. -/
def limited (env : Environment) (w : World) (N : Nat) :
    Nat → Online.Session Unit Buffer Output → List Event →
      Online.Session Unit Buffer Output × List Event
  | _, s, [] => (s,[])
  | t, s, e::es => match s.stop with
    | some _ => (s,[])
    | none => if N ≤ s.state.length then (s,[]) else
      let tail := limited env w N (t+1) (Online.advance env w t hostCode e s) es
      (tail.1,e::tail.2)

theorem limited_prefix (env : Environment) (w : World) (N t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    ∃ tail, es = (limited env w N t s es).2 ++ tail := by
  induction es generalizing t s with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    cases hf : s.stop with
    | some f => exact ⟨e::es,by simp [limited,hf]⟩
    | none =>
      by_cases hn : N ≤ s.state.length
      · exact ⟨e::es,by simp [limited,hf,hn]⟩
      · obtain ⟨tail,ht⟩ := ih (t+1) (Online.advance env w t hostCode e s)
        exact ⟨tail,by simpa [limited,hf,hn] using congrArg (e::·) ht⟩

theorem limited_actual (env : Environment) (w : World) (N t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    (limited env w N t s es).1 =
      Online.execute env w hostCode t s (limited env w N t s es).2 := by
  induction es generalizing t s with
  | nil => rfl
  | cons e es ih =>
    cases hf : s.stop with
    | some f => simp [limited,hf,Online.execute]
    | none =>
      by_cases hn : N ≤ s.state.length
      · simp [limited,hf,hn,Online.execute]
      · simpa [limited,hf,hn,Online.execute] using
          ih (t+1) (Online.advance env w t hostCode e s)

/-- Consistency is by successful INSTALLATION horizon, not by external event
count: read/flip events consume time without creating a port. -/
theorem B3_T3_installation_restriction (env : Environment) (w : World)
    (N M t : Nat) (s : Online.Session Unit Buffer Output) (es : List Event)
    (h : N ≤ M) :
    limited env w N t s (limited env w M t s es).2 = limited env w N t s es := by
  induction es generalizing t s with
  | nil => rfl
  | cons e es ih =>
    cases hf : s.stop with
    | some f => simp [limited,hf]
    | none =>
      by_cases hn : N ≤ s.state.length
      · by_cases hm : M ≤ s.state.length <;> simp [limited,hf,hn,hm]
      · have hm : ¬ M ≤ s.state.length := by omega
        have hi := ih (t+1) (Online.advance env w t hostCode e s)
        have hi1 := congrArg Prod.fst hi
        have hi2 := congrArg Prod.snd hi
        simp [limited,hf,hn,hm]
        exact ⟨hi1, hi2⟩

/-- The actual journal's work entries equal the metered online execution. -/
theorem journal_charges (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    ((produce env w t s es).2.map Entry.cellCharge) = GrowingCost.charges env w t s es := by
  induction es generalizing t s with
  | nil => rfl
  | cons e es ih =>
    cases hf : s.stop with
    | some f => simp [produce,GrowingCost.charges,hf]
    | none => simp [produce,GrowingCost.charges,hf,entry,ih]

theorem total_query_bound (env : Environment) (w : World) (t : Nat)
    (s : Online.Session Unit Buffer Output) (es : List Event) :
    ((produce env w t s es).2.map (fun q => q.queries.length)).sum ≤ es.length := by
  induction es generalizing t s with
  | nil => simp [produce]
  | cons e es ih =>
    cases hf : s.stop with
    | some f => simp [produce,hf]
    | none =>
      have he := entry_query_bound env w t s e
      have ht := ih (t+1) (Online.advance env w t hostCode e s)
      simp only [produce,hf,List.map_cons,List.sum_cons,List.length_cons]
      omega

end B3.GrowingTrace
