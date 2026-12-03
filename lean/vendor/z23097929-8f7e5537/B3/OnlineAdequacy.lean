import B3.Flattening

/-! Bridge between the actual source-querying online driver and mixed-word
semantics. Failure retains the audit/query prefix even though it has no output. -/
namespace B3.Online
open Access
variable {A I C E O : Type}
variable {env : Environment} {world : World}

/-- Artifact is fixed from the actual successful setup. -/
def interpreted (code : Code A I C E O) (artifact : A) :
    Machine (C × Used × Nat) E O :=
  gatedStep env world (fun c e => code.next artifact c e)

def Projection (code : Code A I C E O) (s after : Session A C O)
    (time : Nat) (events : List E) : Prop :=
  let r := B3.run (interpreted (env:=env) (world:=world) code s.artifact)
    (s.state,s.used,time) events
  after.artifact = s.artifact ∧ after.state = r.state.1 ∧
    after.outputs = s.outputs ++ r.outputs ∧ after.stop = r.stop ∧
    after.processed = s.processed + r.processed

/-- The semantic projection uses this submitted execution, not a separate run. -/
theorem execution_projection (code : Code A I C E O) (s : Session A C O)
    (time : Nat) (events : List E) (hs : s.stop = none) :
    Projection (env:=env) (world:=world) code s
      (execute env world code time s events) time events := by
  induction events generalizing time s with
  | nil => simp [Projection, execute, B3.run, hs]
  | cons e es ih =>
    cases hv : (eval env world time (code.next s.artifact s.state e) s.used).value with
    | error f =>
      have hstop : (advance env world time code e s).stop = some f := by
        simp [advance, hs, hv]
      rw [execute, execute_stopped code _ es (time+1) f hstop]
      simp [Projection, interpreted, gatedStep, B3.run, advance, hs, hv]
    | ok outcome =>
      cases outcome with
      | stop f =>
        have hstop : (advance env world time code e s).stop = some f := by
          simp [advance, hs, hv]
        rw [execute, execute_stopped code _ es (time+1) f hstop]
        simp [Projection, interpreted, gatedStep, B3.run, advance, hs, hv]
      | ok c o =>
        let next := advance env world time code e s
        have hn : next.stop = none := by simp [next, advance, hs, hv]
        have hi := ih (s:=next) (time:=time+1) hn
        simpa [Projection, execute, interpreted, gatedStep, B3.run, next,
          advance, hs, hv, List.append_assoc, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using hi

theorem B3_T1_actual_view (code : Code A I C E O) (artifact : A)
    (initial : C) (used : Used) (queries : List Query) (time : Nat)
    (events : List E) :
    let s := start artifact initial used queries
    let r := B3.run (interpreted (env:=env) (world:=world) code artifact)
      (initial,used,time) events
    let actual := execute env world code time s events
    (actual.outputs,actual.stop,actual.processed) = (r.outputs,r.stop,r.processed) := by
  have h := execution_projection (env:=env) (world:=world) code
    (start artifact initial used queries) time events rfl
  obtain ⟨_, _, ho, hf, hp⟩ := h
  simp only [start, List.nil_append, Nat.zero_add] at ho hf hp
  exact Prod.ext ho (Prod.ext hf hp)

end B3.Online
