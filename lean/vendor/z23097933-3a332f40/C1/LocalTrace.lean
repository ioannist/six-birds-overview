import C1.LawExecution

/-! Local node event unfolding only. This is not a composed controller/plant
protocol and supplies no bridge or assume-guarantee discharge. -/
namespace C1.Local
open C1 Execution

structure Session (n : Nat) where
  state : Option (Fin n)
  tick : Nat := 0
  used : List Key := []
  stopped : Option Fault := none

structure Event (n i o : Nat) where
  before : Session n
  request : Fin i
  after : Session n
  value : Value n o
  query : Option Query
  work : Nat

 def step (T : Table n i o) (ctx : Context) (key : Key)
    (s : Session n) (u : Fin i) (p : Provider) : Session n × Option (Event n i o) :=
  match s.stopped with
  | some _ => (s,none)
  | none =>
    match s.state with
    | none =>
      let t : Session n:=⟨none,s.tick+1,s.used,some .uninitialized⟩
      (t,some ⟨s,u,t,.inl .uninitialized,none,2⟩)
    | some x =>
      let r:=admittedInvoke T ctx key x u s.tick s.used p
      let t : Session n:=⟨some r.postState,s.tick+1,r.used,
        match r.value with | .inl f=>some f | .inr _=>none⟩
      (t,some ⟨s,u,t,r.value,r.query,r.work⟩)

 def run (T : Table n i o) (ctx : Context) (key : Key) (p : Provider) :
    Session n → List (Fin i) → Session n × List (Event n i o)
  | s,[] => (s,[])
  | s,u::us =>
    let a:=step T ctx key s u p
    let rest:=run T ctx key p a.1 us
    (rest.1,a.2.toList++rest.2)

 theorem local_append (T : Table n i o) (ctx : Context) (key : Key) (p : Provider)
    (s : Session n) (a b : List (Fin i)) :
    run T ctx key p s (a++b) =
      let left:=run T ctx key p s a
      let right:=run T ctx key p left.1 b
      (right.1,left.2++right.2) := by
  induction a generalizing s with
  | nil => simp [run]
  | cons u a ih => simp [run,ih,List.append_assoc]

 theorem failed_inert (T : Table n i o) (ctx : Context) (key : Key) (p : Provider)
    (s : Session n) (f : Fault) (h : s.stopped=some f) (word : List (Fin i)) :
    run T ctx key p s word=(s,[]) := by
  induction word with
  | nil => rfl
  | cons u w ih => simp [run,step,h,ih]

 theorem successful_step_clock (T : Table n i o) (ctx : Context) (key : Key)
    (s : Session n) (u : Fin i) (p : Provider) (h : s.stopped=none) :
    (step T ctx key s u p).1.tick=s.tick+1 := by
  cases hs:s.state <;> simp [step,h,hs]

 theorem event_count (T : Table n i o) (ctx : Context) (key : Key) (p : Provider)
    (s : Session n) (word : List (Fin i)) :
    (run T ctx key p s word).2.length≤word.length := by
  induction word generalizing s with
  | nil => simp [run]
  | cons u w ih =>
    have h:=ih (step T ctx key s u p).1
    cases he:(step T ctx key s u p).2 <;> simp [run,he,List.length_append] at * <;> omega

end C1.Local
