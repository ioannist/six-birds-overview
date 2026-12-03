import EffectiveReceipts.Oracle.Semantics
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace EffectiveReceipts.OracleCode

/-- A proof-friendly presentation of the SAME dispatch machine. No change of
fuel convention: the terminal return observation is one dispatch. -/
def prependResult (q : Option Query) : RunResult → RunResult
  | .done y qs n => .done y (q.toList ++ qs) (n+1)
  | .pending s qs n => .pending s (q.toList ++ qs) (n+1)

def prefixResult (qs : List Query) (n : Nat) : RunResult → RunResult
  | .done y tail k => .done y (qs++tail) (n+k)
  | .pending s tail k => .pending s (qs++tail) (n+k)

def runTrace (A : Oracle) : Nat → Config → RunResult
  | 0,s => .pending s [] 0
  | n+1,s => match step A s with
      | .halt v => .done v [] 1
      | .next t q => prependResult q (runTrace A n t)

def RunResult.queries : RunResult → List Query
  | .done _ qs _ | .pending _ qs _ => qs

def StepResult.queries : StepResult → List Query
  | .halt _ => []
  | .next _ q => q.toList

@[simp] theorem queries_prepend (q : Option Query) (r : RunResult) :
    (prependResult q r).queries=q.toList++r.queries := by cases r <;> rfl

theorem runFrom_eq_runTrace (A : Oracle) (fuel : Nat) (s : Config)
    (h : List Query) (n : Nat) :
    runFrom A fuel s h n = prefixResult h.reverse n (runTrace A fuel s) := by
  induction fuel generalizing s h n with
  | zero => simp [runFrom,runTrace,prefixResult]
  | succ fuel ih =>
      cases hs : step A s with
      | halt v => simp [runFrom, runTrace, hs, prefixResult]
      | next t q =>
          cases q with
          | none =>
              simp only [runFrom, runTrace, hs]
              rw [ih]
              cases runTrace A fuel t <;>
                simp [prefixResult, prependResult, Nat.add_comm] <;> omega
          | some q =>
              simp only [runFrom, runTrace, hs]
              rw [ih]
              cases runTrace A fuel t <;>
                simp [prefixResult,prependResult,List.reverse_cons,List.append_assoc,Nat.add_comm]
                <;> omega

theorem run_eq_runTrace (A : Oracle) (fuel : Nat) (p : Code) (x : Nat) :
    run A fuel p x = runTrace A fuel ⟨.call p x,[]⟩ := by
  rw [run,runFrom_eq_runTrace]
  cases runTrace A fuel ⟨.call p x,[]⟩ <;> simp [prefixResult]

theorem trace_success_succ {A n s y qs k}
    (h : runTrace A n s = .done y qs k) :
    runTrace A (n+1) s = .done y qs k := by
  induction n generalizing s y qs k with
  | zero => simp [runTrace] at h
  | succ n ih =>
      cases hs : step A s with
      | halt v =>
          rw [runTrace, hs] at h ⊢
          exact h
      | next t q =>
          rw [runTrace, hs] at h ⊢
          cases hr : runTrace A n t with
          | pending u ts j => simp [hr, prependResult] at h
          | done v ts j =>
              have hv := ih hr
              simpa [hr, hv, prependResult] using h

theorem trace_success_mono {A n m s y qs k} (hnm : n≤m)
    (h : runTrace A n s = .done y qs k) :
    runTrace A m s = .done y qs k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction j with
  | zero => simpa using h
  | succ j ih =>
      simpa [Nat.add_assoc] using trace_success_succ ih

theorem run_success_mono {A p x n m y qs k} (hnm : n≤m)
    (h : run A n p x = .done y qs k) :
    run A m p x = .done y qs k := by
  simpa [run_eq_runTrace] using trace_success_mono hnm (by simpa [run_eq_runTrace] using h)

theorem run_success_unique {A p x n m y z qs ts k j}
    (hy : run A n p x = .done y qs k) (hz : run A m p x = .done z ts j) :
    y=z ∧ qs=ts ∧ k=j := by
  have h1 := run_success_mono (le_max_left n m) hy
  have h2 := run_success_mono (le_max_right n m) hz
  rw [h1] at h2
  cases h2
  exact ⟨rfl,rfl,rfl⟩

/-- Exact finite transcript agreement, including false answers. -/
theorem step_replay (A B : Oracle) (s : Config)
    (h : ∀q∈(step A s).queries, A q.index=B q.index) :
    step B s=step A s := by
  rcases s with ⟨job,stack⟩
  cases job with
  | call p x =>
      cases p <;> try rfl
      have hx : A x=B x := h ⟨x,A x⟩ (by simp [step,StepResult.queries])
      simp [step,hx]
  | ret v => cases stack <;> rfl

theorem step_queries_valid (A : Oracle) (s : Config) :
    ∀q∈(step A s).queries, q.answer=A q.index := by
  rcases s with ⟨job,stack⟩
  cases job with
  | call p x => cases p <;> simp [step,StepResult.queries]
  | ret v =>
      cases stack with
      | nil => simp [step,StepResult.queries]
      | cons f fs =>
          cases f <;> simp [step, StepResult.queries] <;>
            split_ifs <;> simp

theorem runTrace_queries_valid (A : Oracle) (n : Nat) (s : Config) :
    ∀q∈(runTrace A n s).queries, q.answer=A q.index := by
  induction n generalizing s with
  | zero => simp [runTrace,RunResult.queries]
  | succ n ih =>
      cases hs : step A s with
      | halt v => simp [runTrace,hs,RunResult.queries]
      | next t q =>
          intro r hr
          have hmem : r∈q.toList++(runTrace A n t).queries := by simpa [runTrace,hs] using hr
          rcases List.mem_append.mp hmem with hq | ht
          · exact step_queries_valid A s r (by simpa [hs,StepResult.queries] using hq)
          · exact ih t r ht

theorem runTrace_replay (A B : Oracle) (n : Nat) (s : Config)
    (h : ∀q∈(runTrace A n s).queries, A q.index=B q.index) :
    runTrace B n s=runTrace A n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      cases hs : step A s with
      | halt v =>
          have he := step_replay A B s (by simp [hs,StepResult.queries])
          simp [runTrace,he,hs]
      | next t q =>
          have hh : ∀r∈q.toList, A r.index=B r.index := by
            intro r hr
            exact h r (by simp [runTrace,hs,List.mem_append,hr])
          have ht : ∀r∈(runTrace A n t).queries, A r.index=B r.index := by
            intro r hr
            exact h r (by simp [runTrace,hs,List.mem_append,hr])
          have he := step_replay A B s (by simpa [hs,StepResult.queries] using hh)
          simp [runTrace,he,hs,ih t ht]

theorem run_replay {A B p x n y qs k}
    (hr : run A n p x=.done y qs k)
    (h : ∀q∈qs, A q.index=B q.index) : run B n p x=.done y qs k := by
  rw [run_eq_runTrace] at hr ⊢
  rw [runTrace_replay A B n _ (by simpa [hr,RunResult.queries] using h),hr]

/-- Positive support from the odd X-channel of a successful A-join-X run. -/
def positiveUse (qs : List Query) : Finset Nat :=
  ((qs.filter (fun q => q.answer && decide (q.index % 2 = 1))).map
    (fun q => q.index / 2)).toFinset

def finiteOracle (F : Finset Nat) : Oracle := fun n => decide (n ∈ F)

theorem positiveUse_subset {A X p x n y qs k}
    (h : run (oracleJoin A X) n p x=.done y qs k) :
    ∀i∈positiveUse qs, X i=true := by
  have hv := runTrace_queries_valid (oracleJoin A X) n ⟨.call p x,[]⟩
  rw [←run_eq_runTrace,h] at hv
  intro i hi
  simp only [positiveUse,List.mem_toFinset,List.mem_map,List.mem_filter] at hi
  rcases hi with ⟨q,⟨hq,hqbit⟩,rfl⟩
  have hqv := hv q hq
  have hodd : q.index%2=1 := by simpa using (Bool.and_eq_true_iff.mp hqbit).2
  have htrue : q.answer=true := (Bool.and_eq_true_iff.mp hqbit).1
  simpa [oracleJoin,hodd,htrue] using hqv.symm

theorem positive_trace_agreement {A X p x n y qs k}
    (h : run (oracleJoin A X) n p x=.done y qs k) :
    ∀q∈qs, oracleJoin A X q.index =
      oracleJoin A (finiteOracle (positiveUse qs)) q.index := by
  have hv := runTrace_queries_valid (oracleJoin A X) n ⟨.call p x,[]⟩
  rw [←run_eq_runTrace,h] at hv
  intro q hq
  by_cases he : q.index%2=0
  · simp [oracleJoin,he]
  · have ho : q.index%2=1 := by have := Nat.mod_lt q.index (by decide : 0<2);omega
    have hqv : q.answer = X (q.index / 2) := by simpa [oracleJoin,he] using hv q hq
    cases ha : q.answer with
    | false =>
        have hn : q.index/2 ∉ positiveUse qs := by
          intro hin
          have hp := positiveUse_subset h _ hin
          rw [←hqv,ha] at hp
          contradiction
        simp [oracleJoin,he,finiteOracle,hn,←hqv,ha]
    | true =>
        have hp : q.index/2 ∈ positiveUse qs := by
          simp [positiveUse]
          exact ⟨q,⟨hq,by simp [ha,ho]⟩,rfl⟩
        simp [oracleJoin,he,finiteOracle,hp,←hqv,ha]

theorem positive_run_on_finite_use {A X p x n y qs k}
    (h : run (oracleJoin A X) n p x=.done y qs k) :
    run (oracleJoin A (finiteOracle (positiveUse qs))) n p x=.done y qs k :=
  run_replay h (positive_trace_agreement h)

end EffectiveReceipts.OracleCode
