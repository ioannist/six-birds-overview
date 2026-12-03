import C1.Protocol.Composition

/-! Independent inductive sequential execution judgments, finite observed words,
and exact pushforward over any supplied finite joint source-fixture law. Native
primitive semantics and the concrete law bridge are supplied by earlier modules;
no global source independence or success is built into a status field. -/
namespace C1.Protocol
open C1 Execution

inductive JudgedStages (c : Config nf mf nb mb) (p : Provider) :
    State nf nb → List Phase → Fin 2 → Result nf nb → Prop where
  | nil (s : State nf nb) (i : Fin 2) :
      JudgedStages c p s [] i (s,[],if s.fault.isSome then none else some i)
  | refused (s : State nf nb) (ph : Phase) (ps : List Phase) (i : Fin 2)
      (r : Result nf nb) (first : call c p s ph i=r) (noOutput : r.2.2=none) :
      JudgedStages c p s (ph::ps) i r
  | next (s : State nf nb) (ph : Phase) (ps : List Phase) (i o : Fin 2)
      (a b : Result nf nb) (first : call c p s ph i=a) (output : a.2.2=some o)
      (tail : JudgedStages c p a.1 ps o b) :
      JudgedStages c p s (ph::ps) i (b.1,a.2.1++b.2.1,b.2.2)

 theorem C1_T4_judged_stages (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (ps : List Phase) (i : Fin 2) (r : Result nf nb) :
    JudgedStages c p s ps i r ↔ sequence c p s ps i=r := by
  constructor
  · intro h
    induction h with
    | nil=>rfl
    | refused s ph ps i r h ho=>simp [sequence,h,ho]
    | next s ph ps i o a b h ho ht ih=>simp [sequence,h,ho,ih]
  · intro h
    subst r
    induction ps generalizing s i with
    | nil=>exact .nil s i
    | cons ph ps ih=>
      cases ho:(call c p s ph i).2.2 with
      | none=>
        simpa [sequence,ho] using JudgedStages.refused (c:=c) (p:=p) s ph ps i (call c p s ph i) rfl ho
      | some o=>
        simpa [sequence,ho] using JudgedStages.next (c:=c) (p:=p) s ph ps i o (call c p s ph i)
          (sequence c p (call c p s ph i).1 ps o) rfl ho (ih (call c p s ph i).1 o)

inductive JudgedWord (c : Config nf mf nb mb) (p : Provider) :
    State nf nb → List (Fin 2) → State nf nb × List (Event nf nb) → Prop where
  | nil (s : State nf nb) : JudgedWord c p s [] (s,[])
  | cons (s : State nf nb) (r : Fin 2) (rs : List (Fin 2))
      (a : Result nf nb) (t : State nf nb) (es : List (Event nf nb))
      (first : JudgedStages c p s stages r a) (tail : JudgedWord c p a.1 rs (t,es)) :
      JudgedWord c p s (r::rs) (t,a.2.1++es)

 theorem C1_T4_judged_word (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (rs : List (Fin 2)) (result : State nf nb × List (Event nf nb)) :
    JudgedWord c p s rs result ↔ run c p s rs=result := by
  constructor
  · intro h
    induction h with
    | nil=>rfl
    | cons s r rs a t es h ht ih=>
      have he:round c p s r=a:=(C1_T4_judged_stages _ _ _ _ _ _).mp h
      simp [run,he,ih]
  · intro h
    subst result
    induction rs generalizing s with
    | nil=>exact .nil s
    | cons r rs ih=>
      exact .cons s r rs (round c p s r) (run c p (round c p s r).1 rs).1
        (run c p (round c p s r).1 rs).2
        ((C1_T4_judged_stages _ _ _ _ _ _).mpr rfl) (ih (round c p s r).1)

 theorem C1_T4_word_unique (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (rs : List (Fin 2)) (a b : State nf nb × List (Event nf nb))
    (ha : JudgedWord c p s rs a) (hb : JudgedWord c p s rs b) : a=b :=
  ((C1_T4_judged_word _ _ _ _ _).mp ha).symm.trans ((C1_T4_judged_word _ _ _ _ _).mp hb)

/-- Arbitrary finite joint source fixtures include correlated ones and missing
responses. The law is supplied explicitly; source names do not prove it. -/
 theorem C1_T4_actual_word_pushforward (c : Config nf mf nb mb)
    (μ : FiniteLaw.Law Ω) (providers : Ω → Provider) (initial : Ω → State nf nb)
    (word : List (Fin 2)) (reference : Ω → State nf nb × List (Event nf nb))
    (judged : ∀ ω,JudgedWord c (providers ω) (initial ω) word (reference ω))
    (test : State nf nb × List (Event nf nb) → Rat) :
    FiniteLaw.expect (FiniteLaw.map μ (fun ω=>run c (providers ω) (initial ω) word)) test =
    FiniteLaw.expect (FiniteLaw.map μ reference) test := by
  apply FiniteLaw.C1_T4_execution_pushforward
  intro ω
  exact (C1_T4_judged_word _ _ _ _ _).mp (judged ω)

 theorem call_event_bound (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (ph : Phase) (i : Fin 2) : (call c p s ph i).2.1.length≤1 := by
  unfold call
  split
  · simp
  · cases ph <;> simp only [controllerCall,plantCall,forwardCall,backwardCall]
    all_goals split <;> simp

 theorem C1_T4_sequence_event_bound (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (ps : List Phase) (i : Fin 2) :
    (sequence c p s ps i).2.1.length≤ps.length := by
  induction ps generalizing s i with
  | nil=>simp [sequence]
  | cons ph ps ih=>
    have ha:=call_event_bound c p s ph i
    cases ho : (call c p s ph i).2.2 with
    | none =>
      simp [sequence,ho]
      omega
    | some o =>
      have hb:=ih (call c p s ph i).1 o
      simp only [sequence,ho,List.length_append,List.length_cons]
      omega

 theorem C1_T4_word_event_bound (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (rs : List (Fin 2)) :
    (run c p s rs).2.length≤5*rs.length := by
  induction rs generalizing s with
  | nil=>simp [run]
  | cons r rs ih=>
    have ha : (sequence c p s stages r).2.1.length ≤ 5 := by
      simpa [stages] using C1_T4_sequence_event_bound c p s stages r
    have hb:=ih (round c p s r).1
    simp only [run,List.length_append,List.length_cons]
    dsimp [round] at hb ⊢
    omega

/-- A same-boundary append retains a supplied old journal. No pre-existing
occurrence or past-source authentication follows from this algebraic equation. -/
 theorem C1_T4_history_append (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (prior : List (Event nf nb)) (a b : List (Fin 2)) :
    prior++(run c p s (a++b)).2 =
      (prior++(run c p s a).2)++(run c p (run c p s a).1 b).2 := by
  rw [C1_T4_run_append]
  simp [List.append_assoc]

end C1.Protocol
