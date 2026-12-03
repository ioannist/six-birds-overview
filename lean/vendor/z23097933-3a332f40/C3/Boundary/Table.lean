import C3.Boundary.Recovery

/-! Literal finite recovery construction. It checks all source rows, not a
preselected decoder catalogue. Its lookup code is the exact finite row list.
The Python representation erases diagnostic source indices to these pairs. -/
namespace C3.Boundary.Table
abbrev Row := List Nat × List Nat

def clash (a b : Row) : Prop := a.1=b.1 ∧ a.2≠b.2
instance (a b:Row) : Decidable (clash a b) := inferInstanceAs (Decidable (a.1=b.1 ∧ a.2≠b.2))

def lookup : List Row → List Nat → Option (List Nat)
  | [],_ => none
  | a::xs,k => if a.1=k then some a.2 else lookup xs k

def findConflict (a:Row) : List Row → Option Row
  | [] => none
  | b::xs => if clash a b then some b else findConflict a xs

def findSplit : List Row → Option (Row × Row)
  | [] => none
  | a::xs => match findConflict a xs with
    | some b => some (a,b)
    | none => findSplit xs

def Consistent (xs:List Row) : Prop :=
  ∀ a∈xs,∀ b∈xs,a.1=b.1 → a.2=b.2

theorem conflict_sound (a b:Row) (xs:List Row)
    (h:findConflict a xs=some b) : b∈xs ∧ clash a b := by
  induction xs with
  | nil => simp [findConflict] at h
  | cons c xs ih =>
    by_cases hc:clash a c
    · simp [findConflict,hc] at h
      subst b
      exact ⟨by simp,hc⟩
    · simp [findConflict,hc] at h
      obtain ⟨hm,hs⟩:=ih h
      exact ⟨List.mem_cons_of_mem _ hm,hs⟩

theorem conflict_none (a:Row) (xs:List Row) :
    findConflict a xs=none ↔ ∀b∈xs,¬clash a b := by
  induction xs with
  | nil => simp [findConflict]
  | cons b xs ih =>
    by_cases hb:clash a b
    · simp [findConflict,hb]
    · simp [findConflict,hb,ih]

theorem split_sound (xs:List Row) (a b:Row) (h:findSplit xs=some (a,b)) :
    a∈xs ∧ b∈xs ∧ clash a b := by
  induction xs with
  | nil => simp [findSplit] at h
  | cons c xs ih =>
    cases hc:findConflict c xs with
    | some d =>
      simp [findSplit,hc] at h
      rcases h with ⟨rfl,rfl⟩
      obtain ⟨hd,hcl⟩:=conflict_sound c d xs hc
      exact ⟨by simp,List.mem_cons_of_mem _ hd,hcl⟩
    | none =>
      simp [findSplit,hc] at h
      obtain ⟨ha,hb,hcl⟩:=ih h
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hcl⟩

theorem split_none (xs:List Row) : findSplit xs=none ↔ Consistent xs := by
  induction xs with
  | nil => simp [findSplit,Consistent]
  | cons a xs ih =>
    cases hc:findConflict a xs with
    | some b =>
      obtain ⟨hb,hcl⟩:=conflict_sound a b xs hc
      constructor
      · simp [findSplit,hc]
      · intro h
        exact False.elim (hcl.2 (h a (by simp) b (by simp [hb]) hcl.1))
    | none =>
      have hn:∀b∈xs,¬clash a b := (conflict_none a xs).mp hc
      rw [findSplit,hc,ih]
      constructor
      · intro h s hs t ht he
        rcases List.mem_cons.mp hs with hsa|hs
        · subst s
          rcases List.mem_cons.mp ht with hta|ht
          · subst t; rfl
          · by_contra ne; exact hn t ht ⟨he,ne⟩
        · rcases List.mem_cons.mp ht with hta|ht
          · subst t
            by_contra ne
            exact hn s hs ⟨he.symm,Ne.symm ne⟩
          · exact h s hs t ht he
      · intro h s hs t ht he
        exact h s (by simp [hs]) t (by simp [ht]) he

theorem lookup_reached (xs:List Row) (h:Consistent xs) (r:Row) (hr:r∈xs) :
    lookup xs r.1=some r.2 := by
  induction xs with
  | nil => simp at hr
  | cons a xs ih =>
    by_cases he:a.1=r.1
    · have hv:=h a (by simp) r hr he
      simp [lookup,he,hv]
    · have hm:r∈xs := by
        rcases List.mem_cons.mp hr with hh|hh
        · subst r; exact False.elim (he rfl)
        · exact hh
      have ht:Consistent xs := by
        intro s hs t ht e
        exact h s (by simp [hs]) t (by simp [ht]) e
      simpa [lookup,he] using ih ht hm

theorem lookup_domain (xs:List Row) (k:List Nat) :
    (lookup xs k).isSome=true ↔ ∃r∈xs,r.1=k := by
  induction xs with
  | nil => simp [lookup]
  | cons a xs ih =>
    by_cases he:a.1=k <;> simp [lookup,he,ih]

inductive Certificate where
  | decoder (code:List Row)
  | split (left right:Row)
  deriving DecidableEq, Repr

def construct (xs:List Row) : Certificate :=
  match findSplit xs with
  | some (a,b)=>.split a b
  | none=>.decoder xs

def Valid (xs:List Row) : Certificate → Prop
  | .decoder code =>
      (∀r∈xs,lookup code r.1=some r.2) ∧ (∀r∈code,∃s∈xs,s.1=r.1)
  | .split a b => a∈xs ∧ b∈xs ∧ clash a b

def check (xs:List Row) : Certificate → Bool
  | .decoder code =>
      xs.all (fun r=>decide (lookup code r.1=some r.2)) &&
      code.all (fun r=>xs.any (fun s=>decide (s.1=r.1)))
  | .split a b => decide (a∈xs) && decide (b∈xs) && decide (clash a b)

theorem C3_T1_checker (xs:List Row) (cert:Certificate) :
    check xs cert=true ↔ Valid xs cert := by
  cases cert with
  | decoder code => simp [check,Valid,List.all_eq_true,List.any_eq_true]
  | split left right =>
      simp only [check, Valid, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hl, hr⟩, hc⟩
        exact ⟨hl, hr, hc⟩
      · rintro ⟨hl, hr, hc⟩
        exact ⟨⟨hl, hr⟩, hc⟩

theorem C3_T1_construct_sound (xs:List Row) : Valid xs (construct xs) := by
  cases hs:findSplit xs with
  | none =>
    simp only [construct,hs,Valid]
    exact ⟨lookup_reached xs ((split_none xs).mp hs),fun r hr=>⟨r,hr,rfl⟩⟩
  | some pair =>
    rcases pair with ⟨a,b⟩
    simpa [construct,hs,Valid] using split_sound xs a b hs

theorem C3_T1_construct_accepted (xs:List Row) : check xs (construct xs)=true :=
  (C3_T1_checker xs _).mpr (C3_T1_construct_sound xs)

theorem C3_T1_decoder_iff_consistent (xs:List Row) :
    (∃code,construct xs=.decoder code) ↔ Consistent xs := by
  cases hs:findSplit xs with
  | none => simp [construct,hs,(split_none xs).mp hs]
  | some pair =>
    have hn:¬Consistent xs := by
      intro hc
      have he:findSplit xs=none := (split_none xs).mpr hc
      simp [hs] at he
    simp [construct,hs,hn]

theorem C3_T1_checked_decoder_consistent (xs code:List Row)
    (h:Valid xs (.decoder code)) : Consistent xs := by
  intro a ha b hb he
  have h1:=h.1 a ha
  have h2:=h.1 b hb
  rw [he] at h1
  exact Option.some.inj (h1.symm.trans h2)

abbrev Source (xs:List Row) := {r:Row // r∈xs}

theorem C3_T1_source_factor (xs:List Row) (h:Consistent xs) :
    C3.Boundary.Recovers (fun s:Source xs=>s.val.1) (fun s:Source xs=>s.val.2) := by
  apply (C3.Boundary.C3_T1_recovery_iff _ _).mpr
  intro s t he
  exact h s.val s.property t.val t.property he

theorem C3_T1_wrong_decoder_not_impossibility :
    ¬Valid [([0],[1])] (.decoder [([0],[0])]) ∧
    Valid [([0],[1])] (construct [([0],[1])]) := by
  constructor
  · intro h
    have bad := h.1 ([0], [1]) (by simp)
    simp [lookup] at bad
  · exact C3_T1_construct_sound _

theorem C3_T1_unused_key_refused : lookup [([0],[1])] [3]=none := by rfl

theorem C3_T1_empty_constructor : construct []=.decoder [] := rfl
end C3.Boundary.Table
