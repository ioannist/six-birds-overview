import C1.Access.Program
import C1.Bridge.Runtime

namespace C1.Access
open C1 Execution Mediation

structure Session (Z : Type) where
  memory : Option Z
  tick : Nat
  used : List Key
  stopped : Option BridgeFault

structure Event (Z O I : Type) where
  before : Session Z
  message : O
  after : Session Z
  result : Except BridgeFault (Z × I)
  accesses : List Record
  work : Nat

def «initialize» (code : Program Z) (ctx : Context) (allow : List Key) (p : Provider)
    (tick : Nat) (used : List Key) : Session Z × Result Z :=
  let r:=eval ctx allow tick p code used
  let s:Session Z:=match r.value with
    | .error f=>⟨none,tick+1,r.used,some f⟩
    | .ok z=>⟨some z,tick+1,r.used,none⟩
  (s,r)

def step (handler : Z → O → Program (Z × I)) (ctx : Context) (allow : List Key)
    (p : Provider) (s : Session Z) (o : O) : Session Z × Option (Event Z O I) :=
  match s.stopped with
  | some _ => (s,none)
  | none =>
    let r:Result (Z × I):=match s.memory with
      | none=>⟨.error .noInitial,s.used,[],1⟩
      | some z=>eval ctx allow s.tick p (handler z o) s.used
    let t:Session Z:=match r.value with
      | .error f=>⟨s.memory,s.tick+1,r.used,some f⟩
      | .ok (z,_)=>⟨some z,s.tick+1,r.used,none⟩
    (t,some ⟨s,o,t,r.value,r.records,r.work+1⟩)

def run (handler : Z → O → Program (Z × I)) (ctx : Context) (allow : List Key)
    (p : Provider) : Session Z → List O → Session Z × List (Event Z O I)
  | s,[] => (s,[])
  | s,o::os => let a:=step handler ctx allow p s o
               let b:=run handler ctx allow p a.1 os
               (b.1,a.2.toList++b.2)

 theorem C1_T3_initialization (code : Program Z) (ctx : Context) (allow : List Key)
    (p q : Provider) (tick h : Nat) (used : List Key)
    (eq:ReleasedEq ctx allow h p q) (ht:tick≤h) :
    «initialize» code ctx allow p tick used=«initialize» code ctx allow q tick used := by
  rw [«initialize»,«initialize»,C1_T3_eval_replay ctx allow h p q eq tick ht]

 theorem step_tick_le (handler : Z → O → Program (Z × I)) (ctx : Context)
    (allow : List Key) (p : Provider) (s : Session Z) (o : O) :
    (step handler ctx allow p s o).1.tick≤s.tick+1 := by
  unfold step
  split
  · exact Nat.le_succ _
  · split
    · simp
    · generalize hr : eval ctx allow s.tick p (handler _ o) s.used = r
      cases hv : r.value <;> simp [hv]

 theorem step_replay (handler : Z → O → Program (Z × I)) (ctx : Context)
    (allow : List Key) (p q : Provider) (s : Session Z) (o : O) (h : Nat)
    (eq:ReleasedEq ctx allow h p q) (ht:s.tick≤h) :
    step handler ctx allow p s o=step handler ctx allow q s o := by
  cases hf:s.stopped
  · cases hm:s.memory
    · simp [step,hf,hm]
    · simp only [step,hf,hm]
      rw [C1_T3_eval_replay ctx allow h p q eq s.tick ht]
  · simp [step,hf]

 theorem C1_T3_prefix_replay (handler : Z → O → Program (Z × I)) (ctx : Context)
    (allow : List Key) (p q : Provider) (s : Session Z) (word : List O) (h : Nat)
    (eq:ReleasedEq ctx allow h p q) (ht:s.tick+word.length≤h) :
    run handler ctx allow p s word=run handler ctx allow q s word := by
  induction word generalizing s with
  | nil => rfl
  | cons o os ih =>
    have hs:=step_replay handler ctx allow p q s o h eq (by simp at ht; omega)
    have hh:=(step_tick_le handler ctx allow q s o)
    simp only [run,hs]
    rw [ih (step handler ctx allow q s o).1 (by simp only [List.length_cons] at ht; omega)]

 theorem run_append (handler : Z → O → Program (Z × I)) (ctx : Context)
    (allow : List Key) (p : Provider) (s : Session Z) (a b : List O) :
    run handler ctx allow p s (a++b)=
      let u:=run handler ctx allow p s a
      let v:=run handler ctx allow p u.1 b
      (v.1,u.2++v.2) := by
  induction a generalizing s with
  | nil => rfl
  | cons o a ih => simp [run,ih,List.append_assoc]

/-- The stored mediator can have explicit failure-memory updates. Its own
invocation replay supplies the same driver argument without throwing them away. -/
 theorem C1_T3_stored_initialized (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p q : Provider) (tick h : Nat) (used : List Key) (eq:ReleasedEq ctx allow h p q)
    (ht:tick≤h) :
    «initialize» B.initial ctx allow p tick used=«initialize» B.initial ctx allow q tick used :=
  C1_T3_initialization B.initial ctx allow p q tick h used eq ht
end C1.Access
