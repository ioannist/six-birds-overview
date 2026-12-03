import B4.Operational

namespace B4

structure Event where
  tick : Nat
  request : Request
  before : Live
  after : Live
  outcome : Except Fault Output
  charge : Charge
  micro : List Micro
  deriving DecidableEq, Repr

structure Session where
  live : Live
  tick : Nat := 0
  gross : Charge := {}
  history : List Event := []
  fault : Option Fault := none
  deriving DecidableEq, Repr

def faultOf : Except Fault A → Option Fault
  | .ok _ => none
  | .error f => some f

def stamp (s : Session) (r : Request) (a : Attempt) : Event :=
  ⟨s.tick,r,s.live,a.live,a.outcome,a.charge,a.micro⟩

def advance (c : Context) (w : World) (s : Session) (r : Request) : Session :=
  match s.fault with
  | some _ => s
  | none =>
    let a := attempt c w s.tick s.live r
    ⟨a.live,s.tick+1,s.gross.add a.charge,s.history++[stamp s r a],faultOf a.outcome⟩

/-- Recursive value semantics of a streaming driver. advance is inert after fault. -/
def run (c : Context) (w : World) (s : Session) : List Request → Session
  | [] => s
  | r::rs => run c w (advance c w s r) rs

@[simp] theorem run_nil (c : Context) (w : World) (s : Session) : run c w s [] = s := rfl

theorem B4_T1_run_append (c : Context) (w : World) (s : Session) (a b : List Request) :
    run c w s (a++b) = run c w (run c w s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => simpa only [List.cons_append,run] using ih (advance c w s x)

theorem advance_stopped (c : Context) (w : World) (s : Session) (r : Request)
    (f : Fault) (h : s.fault = some f) : advance c w s r = s := by simp [advance,h]

theorem B4_T1_stopped (c : Context) (w : World) (s : Session) (rs : List Request)
    (f : Fault) (h : s.fault = some f) : run c w s rs = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [run,advance_stopped c w s r f h] using ih

/-- No event/cost/source action from the unexecuted suffix is appended. -/
theorem B4_T1_failed_prefix (c : Context) (w : World) (s : Session) (a b : List Request)
    (f : Fault) (h : (run c w s a).fault = some f) :
    run c w s (a++b) = run c w s a := by
  rw [B4_T1_run_append]
  exact B4_T1_stopped c w (run c w s a) b f h

def emitted (c : Context) (w : World) (s : Session) : List Request → List Event
  | [] => []
  | r::rs =>
    match s.fault with
    | some _ => []
    | none => stamp s r (attempt c w s.tick s.live r) :: emitted c w (advance c w s r) rs

theorem emitted_stopped (c : Context) (w : World) (s : Session) (rs : List Request)
    (f : Fault) (h : s.fault = some f) : emitted c w s rs = [] := by
  cases rs <;> simp [emitted, h]

theorem B4_T1_history (c : Context) (w : World) (s : Session) (rs : List Request) :
    (run c w s rs).history = s.history ++ emitted c w s rs := by
  induction rs generalizing s with
  | nil => simp [run,emitted]
  | cons r rs ih =>
    cases hs : s.fault with
    | some f => simp [emitted,hs,B4_T1_stopped c w s (r::rs) f hs]
    | none =>
      rw [run,ih]
      simp [advance,emitted,hs,List.append_assoc]

theorem emitted_append (c : Context) (w : World) (s : Session) (a b : List Request) :
    emitted c w s (a++b) = emitted c w s a ++ emitted c w (run c w s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons r a ih =>
    cases hs : s.fault with
    | some f =>
      simp [emitted, hs, B4_T1_stopped c w s (r::a) f hs,
        emitted_stopped c w s b f hs]
    | none => simp [emitted,hs,run,ih]

theorem B4_T1_history_append (c : Context) (w : World) (s : Session) (a b : List Request) :
    (run c w s (a++b)).history =
      s.history ++ emitted c w s a ++ emitted c w (run c w s a) b := by
  rw [B4_T1_history,emitted_append,List.append_assoc]

def eventSum : List Event → Charge
  | [] => {}
  | e::es => e.charge.add (eventSum es)

theorem B4_T1_actual_meter (c : Context) (w : World) (s : Session) (rs : List Request) :
    (run c w s rs).gross = s.gross.add (eventSum (emitted c w s rs)) := by
  induction rs generalizing s with
  | nil => simp [run,emitted,eventSum]
  | cons r rs ih =>
    cases hs : s.fault with
    | some f => simp [emitted,hs,B4_T1_stopped c w s (r::rs) f hs,eventSum]
    | none =>
      rw [run,ih]
      simp [advance,emitted,hs,eventSum,stamp,Charge.add_assoc]

structure SemanticSession where
  live : Live
  tick : Nat
  fault : Option Fault
  outcomes : List (Except Fault Output)
  deriving DecidableEq, Repr

def Session.semantic (s : Session) : SemanticSession := ⟨s.live,s.tick,s.fault,s.history.map Event.outcome⟩

def semanticAdvance (c : Context) (w : World) (s : SemanticSession) (r : Request) : SemanticSession :=
  match s.fault with
  | some _ => s
  | none => let a := meaning c w s.tick s.live r; ⟨a.1,s.tick+1,faultOf a.2,s.outcomes++[a.2]⟩

def semanticRun (c : Context) (w : World) (s : SemanticSession) : List Request → SemanticSession
  | [] => s
  | r::rs => semanticRun c w (semanticAdvance c w s r) rs

theorem advance_semantic (c : Context) (w : World) (s : Session) (r : Request) :
    (advance c w s r).semantic = semanticAdvance c w s.semantic r := by
  cases hs : s.fault with
  | some f => simp [advance,semanticAdvance,Session.semantic,hs]
  | none =>
    have h := B4_T1_local c w s.tick s.live r
    simp only [Attempt.erase] at h
    simp [advance,semanticAdvance,Session.semantic,hs,← h,List.map_append,stamp]

/-- B4-T1: arbitrary finite words concern this actual metered driver. -/
theorem B4_T1_words (c : Context) (w : World) (s : Session) (rs : List Request) :
    (run c w s rs).semantic = semanticRun c w s.semantic rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [run,semanticRun,ih,advance_semantic]

theorem advance_invariant (c : Context) (w : World) (s : Session) (r : Request)
    (h : s.live.WellFormed) : (advance c w s r).live.WellFormed := by
  cases hs : s.fault with
  | some f => simpa [advance,hs] using h
  | none => simpa [advance,hs] using B4_T1_invariant c w s.tick s.live r h

theorem run_invariant (c : Context) (w : World) (s : Session) (rs : List Request)
    (h : s.live.WellFormed) : (run c w s rs).live.WellFormed := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih => exact ih (advance c w s r) (advance_invariant c w s r h)

theorem advance_consumed (c : Context) (w : World) (s : Session) (r : Request) :
    s.live.consumed.Extends (advance c w s r).live.consumed := by
  cases hs : s.fault with
  | some f => simpa [advance,hs] using s.live.consumed.extends_refl
  | none => simpa [advance,hs] using B4_T1_consumed c w s.tick s.live r

theorem run_consumed (c : Context) (w : World) (s : Session) (rs : List Request) :
    s.live.consumed.Extends (run c w s rs).live.consumed := by
  induction rs generalizing s with
  | nil => exact s.live.consumed.extends_refl
  | cons r rs ih => exact Mask.extends_trans (advance_consumed c w s r) (ih (advance c w s r))

/-- Independent chronological big-step relation over the partial package meaning.
The source semantics, not an arbitrary "accepted" flag, fixes every successor. -/
inductive Executes (c : Context) (w : World) : SemanticSession → List Request → SemanticSession → Prop where
  | nil (s) : Executes c w s [] s
  | cons {s m t r rs} (head : semanticAdvance c w s r = m)
      (tail : Executes c w m rs t) : Executes c w s (r::rs) t

theorem executes_iff (c : Context) (w : World) (s t : SemanticSession) (rs : List Request) :
    Executes c w s rs t ↔ semanticRun c w s rs = t := by
  constructor
  · intro h; induction h with
    | nil => rfl
    | cons hh ht ih => simpa [semanticRun,hh] using ih
  · intro h
    induction rs generalizing s with
    | nil => subst t; exact .nil s
    | cons r rs ih => exact .cons rfl (ih (semanticAdvance c w s r) h)

theorem B4_T1_execution (c : Context) (w : World) (s : Session) (rs : List Request) :
    Executes c w s.semantic rs (run c w s rs).semantic :=
  (executes_iff c w _ _ rs).mpr (B4_T1_words c w s rs).symm

end B4
