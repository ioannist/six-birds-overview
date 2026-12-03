import C2.Control.Kernel

/-! Finite descending equations and a positive-support spoiling path.
A spoiling path is an existential adverse outcome, NOT almost-sure failure. -/
namespace C2.Control

def stage [DecidableEq S] [DecidableEq M] (G : System S M) (n : Nat) : S → Bool :=
  TypedWhy.controlStage (b1Model G) (fun _ _=>true) n

theorem stage_zero [DecidableEq S] [DecidableEq M] (G : System S M) : stage G 0=G.safe := rfl

theorem stage_succ [DecidableEq S] [DecidableEq M] (G : System S M) (n : Nat) (s : S) :
    stage G (n+1) s=true ↔ Pre G (fun t=>stage G n t=true) s :=
  (TypedWhy.controlPre_spec (b1Model G) (fun _ _=>true) (stage G n) s).trans
    (C2_T3_B1_adapter G _ s)

theorem C2_T3_stages_descend [DecidableEq S] [DecidableEq M] (G : System S M) (n : Nat) :
    ∀ s,stage G (n+1) s=true → stage G n s=true :=
  TypedWhy.controlStage_descends (b1Model G) (fun _ _=>true) n

theorem C2_T3_postfixed_survives [DecidableEq S] [DecidableEq M] (G : System S M)
    (X : S → Prop) (h:Postfixed G X) (n : Nat) : ∀ s,X s → stage G n s=true := by
  apply TypedWhy.controlStage_contains_postfixed (b1Model G) (fun _ _=>true) X
  intro s hs; exact (C2_T3_B1_adapter G X s).mpr (h s hs)

inductive Spoils (G : System S M) : S → Nat → Prop where
  | badState (s) (h:G.safe s=false) : Spoils G s 0
  | noSchedule (s) (h:G.moves s=[]) : Spoils G s 1
  | emptySupport (s m) (hm:m∈G.moves s) (h:G.post s m=[]) : Spoils G s 1
  | step (s t m n) (hm:m∈G.moves s) (ht:t∈G.post s m) (tail:Spoils G t n) : Spoils G s (n+1)

theorem C2_T3_deletion_witness [DecidableEq S] [DecidableEq M] (G : System S M)
    (n : Nat) (s : S) (h:stage G n s=false) : ∃ k,k≤n ∧ Spoils G s k := by
  classical
  induction n generalizing s with
  | zero=>exact ⟨0,Nat.le_refl _,.badState s h⟩
  | succ n ih=>
    by_cases hs:G.safe s=true
    · by_cases hm:G.moves s=[]
      · exact ⟨1,by omega,.noSchedule s hm⟩
      · have hn:¬ Pre G (fun t=>stage G n t=true) s := by
          intro hp
          have hh:=(stage_succ G n s).mpr hp
          rw [h] at hh; cases hh
        have bad : ∃ m,m∈G.moves s ∧ (G.post s m=[] ∨ ∃ t,t∈G.post s m ∧ stage G n t=false) := by
          by_contra no
          apply hn
          refine ⟨hs,hm,?_⟩
          intro m hmem
          constructor
          · intro he; exact no ⟨m,hmem,Or.inl he⟩
          · intro t ht
            cases he:stage G n t with
            | true=>rfl
            | false=>exact False.elim (no ⟨m,hmem,Or.inr ⟨t,ht,he⟩⟩)
        obtain ⟨m,hmem,he | ⟨t,ht,hfalse⟩⟩:=bad
        · exact ⟨1,by omega,.emptySupport s m hmem he⟩
        · obtain ⟨k,hk,hsp⟩:=ih t hfalse
          exact ⟨k+1,by omega,.step s t m k hmem ht hsp⟩
    · have hf:G.safe s=false := by cases he:G.safe s <;> simp_all
      exact ⟨0,Nat.zero_le _,.badState s hf⟩

theorem C2_T3_spoiler_refutes_kernel [DecidableEq S] [DecidableEq M] (G : System S M)
    {s : S} {n : Nat} (h:Spoils G s n) : kernel G s=false := by
  induction h with
  | badState s hs=>
      cases hk:kernel G s with
      | false=>rfl
      | true=>have hh:=C2_T3_kernel_safe G s hk; rw [hs] at hh; cases hh
  | noSchedule s hs=>exact C2_T3_no_vacuous_deadlock G s (Or.inl hs)
  | emptySupport s m hm hs=>exact C2_T3_no_vacuous_deadlock G s (Or.inr ⟨m,hm,hs⟩)
  | step s t m n hm ht tail ih=>
      cases hk:kernel G s with
      | false=>rfl
      | true=>
        have hh:=(((C2_T3_kernel_fixed G s).mp hk).2.2 m hm).2 t ht
        change kernel G t = true at hh
        rw [ih] at hh; cases hh

/-- A checked full descent beginning at Safe and ending at a fixed stage is
maximal. An arbitrary smaller invariant alone does not pass this condition. -/
theorem C2_T3_fixed_stage_is_kernel [DecidableEq S] [DecidableEq M]
    (G : System S M) (n : Nat) (fixed:∀ s,stage G n s=true ↔ Pre G (fun t=>stage G n t=true) s) :
    ∀ s,stage G n s=kernel G s := by
  intro s
  have toK:=C2_T3_kernel_greatest G (fun t=>stage G n t=true) (fun t ht=>(fixed t).mp ht)
  have toStage:=C2_T3_postfixed_survives G (fun t=>kernel G t=true)
    (fun t ht=>(C2_T3_kernel_fixed G t).mp ht) n
  cases hs:stage G n s with
  | false=>
      cases hk:kernel G s with
      | false=>rfl
      | true=>
          have contra : stage G n s=true := toStage s hk
          rw [hs] at contra
          cases contra
  | true=>
      cases hk:kernel G s with
      | false=>
          have contra : kernel G s=true := toK s hs
          rw [hk] at contra
          cases contra
      | true=>rfl

end C2.Control
