import C1.Access.Initialized

namespace C1.Mediation
open C1 Execution Access Weighted

abbrev State (n : Nat) := Access.Session (Fin n)

structure Event (n o i : Nat) where
  before : State n
  message : Fin o
  after : State n
  result : BridgeFault ⊕ Fin i
  records : List Access.Record
  work : Nat

/-- The caller supplies actual initialized memory. A semantic refusal can update
it; unlike a gateway refusal, this is not forced to be rollback. -/
def step (B : Stored n o m i) (ctx : Context) (allow : List Key) (p : Provider)
    (s : State n) (a : Fin o) : State n × Option (Event n o i) :=
  match s.stopped with
  | some _=>(s,none)
  | none=>match s.memory with
    | none=>
      let t:State n:=⟨none,s.tick+1,s.used,some .noInitial⟩
      (t,some ⟨s,a,t,.inl .noInitial,[],2⟩)
    | some z=>
      let r:=if !ctx.active then RunResult.mk (z,.inl (.node .inactive)) s.used [] 2
        else if !ctx.executionPermitted then RunResult.mk (z,.inl (.node .executionDenied)) s.used [] 2
        else invoke B ctx allow z a s.tick s.used p
      let t:State n:=⟨some r.value.1,s.tick+1,r.used,
        match r.value.2 with | .inl f=>some f | .inr _=>none⟩
      (t,some ⟨s,a,t,r.value.2,r.records,r.work⟩)

/-- Finite mixed successful/refused delivery, with exact stopped prefixes. -/
def run (B : Stored n o m i) (ctx : Context) (allow : List Key) (p : Provider) :
    State n → List (Fin o) → State n × List (Event n o i)
  | s,[] => (s,[])
  | s,a::as => let r:=step B ctx allow p s a
               let v:=run B ctx allow p r.1 as
               (v.1,r.2.toList++v.2)

 theorem step_tick_bound (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p : Provider) (s : State n) (a : Fin o) : (step B ctx allow p s a).1.tick≤s.tick+1 := by
  unfold step
  split
  · exact Nat.le_succ _
  · split <;> simp

 theorem C1_T3_stored_step (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p q : Provider) (s : State n) (a : Fin o) (h : Nat)
    (eq:Access.ReleasedEq ctx allow h p q) (ht:s.tick≤h) :
    step B ctx allow p s a=step B ctx allow q s a := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · simp only
      by_cases ha:ctx.active=true
      · by_cases he:ctx.executionPermitted=true
        · simp only [ha,he,Bool.not_true,cond_false]
          rw [C1_T3_mediator_replay B ctx allow _ a s.tick h s.used p q eq ht]
        · have he':ctx.executionPermitted=false:=Bool.eq_false_of_not_eq_true he
          simp [he']
      · have ha':ctx.active=false:=Bool.eq_false_of_not_eq_true ha
        simp [ha']

 theorem C1_T3_stored_prefix (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p q : Provider) (s : State n) (word : List (Fin o)) (h : Nat)
    (eq:Access.ReleasedEq ctx allow h p q) (ht:s.tick+word.length≤h) :
    run B ctx allow p s word=run B ctx allow q s word := by
  induction word generalizing s with
  | nil => rfl
  | cons a as ih =>
    have hs:=C1_T3_stored_step B ctx allow p q s a h eq (by simp at ht; omega)
    have hb:=step_tick_bound B ctx allow q s a
    simp only [run,hs]
    rw [ih (step B ctx allow q s a).1 (by simp only [List.length_cons] at ht; omega)]

 theorem C1_T2_stored_append (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p : Provider) (s : State n) (a b : List (Fin o)) :
    run B ctx allow p s (a++b)=
      let u:=run B ctx allow p s a
      let v:=run B ctx allow p u.1 b
      (v.1,u.2++v.2) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [run,ih,List.append_assoc]
def start (B : Stored n o m i) (ctx : Context) (allow : List Key) (p : Provider)
    (tick : Nat) (used : List Key) : State n × Access.Result (Fin n) :=
  let r:Access.Result (Fin n):=if !ctx.active then ⟨.error (.node .inactive),used,[],1⟩
    else if !ctx.executionPermitted then ⟨.error (.node .executionDenied),used,[],1⟩
    else Access.eval ctx allow tick p B.initial used
  let s:State n:=match r.value with
    | .error f=>⟨none,tick+1,r.used,some f⟩
    | .ok z=>⟨some z,tick+1,r.used,none⟩
  (s,r)

 theorem C1_T3_start_replay (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p q : Provider) (tick h : Nat) (used : List Key)
    (eq:Access.ReleasedEq ctx allow h p q) (ht:tick≤h) :
    start B ctx allow p tick used=start B ctx allow q tick used := by
  have hr:=Access.C1_T3_eval_replay ctx allow h p q eq tick ht B.initial used
  simp only [start,hr]

 theorem start_tick (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p : Provider) (tick : Nat) (used : List Key) :
    (start B ctx allow p tick used).1.tick=tick+1 := by
  unfold start
  by_cases ha : (!ctx.active) = true
  · simp [ha]
  · by_cases he : (!ctx.executionPermitted) = true
    · simp [ha, he]
    · generalize hr : Access.eval ctx allow tick p B.initial used = r
      cases hv : r.value <;> simp [ha, he, hr, hv]

 theorem C1_T3_initialized_delivery (B : Stored n o m i) (ctx : Context) (allow : List Key)
    (p q : Provider) (tick h : Nat) (used : List Key) (word:List (Fin o))
    (eq:Access.ReleasedEq ctx allow h p q) (ht:tick+1+word.length≤h) :
    run B ctx allow p (start B ctx allow p tick used).1 word=
    run B ctx allow q (start B ctx allow q tick used).1 word := by
  have hs:=C1_T3_start_replay B ctx allow p q tick h used eq (by omega)
  rw [hs]
  exact C1_T3_stored_prefix B ctx allow p q _ word h eq (by simpa [start_tick] using ht)
end C1.Mediation
