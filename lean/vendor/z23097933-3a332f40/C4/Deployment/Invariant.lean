import C4.Deployment.Control
import C4.Input.C3
/-! Relational migration safety, finite words, and whole/part retention.
The new-to-old orientation constrains ALL new protected successors. -/
namespace C4.Deployment
inductive Path {X : Type} (step : X → X → Prop) : X → List X → X → Prop
 | nil (s) : Path step s [] s
 | cons {s t u xs} : step s t → Path step t xs u → Path step s (t::xs) u

 theorem C4_T3_path_invariant {X : Type} (step : X → X → Prop) (I : X → Prop)
    (one : ∀ s t,I s → step s t → I t) {s t xs}
    (p : Path step s xs t) (h:I s) : I t := by
  induction p with
  | nil=>exact h
  | cons first rest ih=>exact ih (one _ _ h first)

 theorem C4_T3_relational_invariant {S X : Type} (old : S → S → Prop)
    (new : X → X → Prop) (R : S → X → Prop) (safe : S → Prop)
    (pres : ∀ s t,safe s → old s t → safe t)
    (sim : ∀ s x y,R s x → new x y → ∃ t,(t=s ∨ old s t) ∧ R t y)
    {s x y xs} (h:safe s) (hr:R s x) (p:Path new x xs y) :
    ∃ t,safe t ∧ R t y := by
  induction p generalizing s with
  | nil=>exact ⟨s,h,hr⟩
  | cons first rest ih=>
    obtain ⟨t,move,related⟩:=sim _ _ _ hr first
    have hs : safe t := by
      rcases move with eq|ht
      · simpa [eq] using h
      · exact pres _ _ h ht
    exact ih hs related

 theorem C4_T3_path_append {X : Type} (step : X → X → Prop) {s t u xs ys}
    (p:Path step s xs t) (q:Path step t ys u) : Path step s (xs++ys) u := by
  induction p with
  | nil=>exact q
  | cons h rest ih=>exact .cons h (ih q)

/-- Rank controls admitted drain steps, not infinite streams of refused calls. -/
 theorem C4_T3_rank_bound {X : Type} (step : X → X → Prop) (rank : X → Nat)
    (decrease : ∀ s t,step s t → rank t<rank s) {s t xs} (p:Path step s xs t) :
    xs.length+rank t≤rank s := by
  induction p with
  | nil=>simp
  | cons h rest ih=>
    have hlt:=decrease _ _ h
    simp only [List.length_cons]
    omega

 theorem C4_T3_whole_square {S W0 W1 : Type} (q0:S→W0) (q1:S→W1)
    (d0:W0→S) (h:∀ s,d0 (q0 s)=s) :
    (fun w=>q1 (d0 w))∘q0=q1 := by
  funext s
  simp [Function.comp_def,h]

 theorem C4_T3_constituent_retention {S W V : Type} (q:S→W) (d:W→S)
    (h:∀ s,d (q s)=s) (r:S→V) : ∀ s,(r∘d) (q s)=r s := by
  intro s
  simp [Function.comp_def,h]

 theorem C4_T3_management_all_readouts {X V : Type} (r:X→V) (s:X×Control)
    (cmd : Nat) (q p e : Bool) (code : Option (List Nat)) :
    r ((onPair s cmd q p e code).1)=r s.1 := rfl

 theorem C4_T3_matching_wire (v : Fin 3) (c : C2.Config) (s : C2.Live)
    (msg : C2.ForwardSlot) (h:s.outgoing=some msg) (answers) :
    C4.Input.invoke v msg.bit (fun b=>C2.selected c (C4.Input.replaceMessage s b) .serve answers)=
    some (C2.selected c s .serve answers) :=
  C4.Input.C4_T2_native_command_context v c s msg h answers

 theorem C4_T3_pending_raw_new_decoder :
    C4.Examples.Codec.interpret [32,0] [1]=some [1,0] ∧
    C4.Examples.Codec.interpret [33,1] [1]=none := by decide

 theorem C4_T3_pending_wrong_same_shape :
    C4.Examples.Codec.interpret [32,1] [1]≠some [1,0] := by decide
end C4.Deployment
