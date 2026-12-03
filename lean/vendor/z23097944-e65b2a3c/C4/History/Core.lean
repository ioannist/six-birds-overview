import Mathlib

/-! C4-T5 history is a sequence of occurrences, not a set of payloads. The
following algebra is generic; the concrete data instantiates all endpoints,
steps, monetary axes and source records below. No occurrence-authentication
claim follows from a well-typed sequence. -/
namespace C4.History

structure Event (S A : Type) where
  before : S
  after : S
  action : A
  deriving DecidableEq, Repr

def Chain {S A : Type} : S → List (Event S A) → S → Prop
  | s, [], t => s=t
  | s, e::es, t => e.before=s ∧ Chain e.after es t

instance {S A:Type} [DecidableEq S] (s:S) (xs:List (Event S A)) (t:S) : Decidable (Chain s xs t) := by
  induction xs generalizing s with
  | nil=>unfold Chain;infer_instance
  | cons e es ih=>
      unfold Chain
      letI : Decidable (Chain e.after es t) := ih e.after
      infer_instance

 theorem C4_T5_chain_append {S A : Type} (xs ys : List (Event S A)) (s t u : S)
    (hx:Chain s xs t) (hy:Chain t ys u) : Chain s (xs++ys) u := by
  induction xs generalizing s with
  | nil => simp only [Chain] at hx; simpa [hx] using hy
  | cons e xs ih => exact ⟨hx.1,ih e.after hx.2⟩

 theorem C4_T5_chain_split {S A : Type} (xs ys : List (Event S A)) (s u : S)
    (h:Chain s (xs++ys) u) : ∃ t,Chain s xs t ∧ Chain t ys u := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons e xs ih =>
      obtain ⟨t,ht,hu⟩ := ih e.after h.2
      exact ⟨t,⟨h.1,ht⟩,hu⟩

 theorem C4_T5_source_word_append {S A : Type} (source:A→List Nat)
    (xs ys : List (Event S A)) :
    ((xs++ys).flatMap (fun e=>source e.action))=
      xs.flatMap (fun e=>source e.action) ++ ys.flatMap (fun e=>source e.action) := by
  simp

/-- A signed delta is used to state exact balance identities without truncating
subtraction. The positive examples separately check all work/debit signs. -/
def change {S A : Type} (value:S→Int) (e:Event S A) := value e.after-value e.before

 theorem C4_T5_telescope {S A : Type} (value:S→Int) (xs:List (Event S A)) (s t:S)
    (h:Chain s xs t) : (xs.map (change value)).sum=value t-value s := by
  induction xs generalizing s with
  | nil => simp only [Chain] at h; simp [h]
  | cons e xs ih =>
      have rest := ih e.after h.2
      simp only [List.map_cons,List.sum_cons,change]
      rw [rest,h.1]
      ring

 theorem C4_T5_vector_telescope {S A I:Type} (value:S→I→Int)
    (xs:List (Event S A)) (s t:S) (h:Chain s xs t) (i:I) :
    (xs.map (change (fun x=>value x i))).sum=value t i-value s i :=
  C4_T5_telescope (fun x=>value x i) xs s t h

/-- An occurrence address includes its run scope and index. Equal payloads
are not evidence of equal occurrence identifiers. -/
def occurrence (scope offset i:Nat) : Nat×Nat := (scope,offset+i)
 theorem C4_T5_occurrence_injective (scope offset:Nat) :
    Function.Injective (occurrence scope offset) := by
  intro i j h
  have e:=congrArg Prod.snd h
  simp only [occurrence] at e
  omega

 theorem C4_T5_duplicate_payload_two_occurrences (scope n:Nat) :
    occurrence scope n 0≠occurrence scope n 1 := by
  simp [occurrence]

 theorem C4_T5_append_retains_history {A:Type} (past fresh:List A) :
    (past++fresh).take past.length=past := by simp

 theorem C4_T5_nonempty_append_not_erase {A:Type} (past fresh:List A)
    (h:fresh≠[]) : past++fresh≠past := by
  intro eq
  have lengths:=congrArg List.length eq
  have hf : 0 < fresh.length := by
    cases fresh with
    | nil => contradiction
    | cons _ _ => simp
  simp only [List.length_append] at lengths
  omega

/-- Restoring a chosen current-state projection says nothing about the equality
of incurred history. It need not restore stores, wallets or native time. -/
 theorem C4_T5_projected_loop_keeps_new_history {S A P:Type}
    (projection:S→P) (s t:S) (h:projection s=projection t)
    (past fresh:List A) (hne:fresh≠[]) :
    projection s=projection t ∧ past++fresh≠past :=
  ⟨h,C4_T5_nonempty_append_not_erase past fresh hne⟩

end C4.History
