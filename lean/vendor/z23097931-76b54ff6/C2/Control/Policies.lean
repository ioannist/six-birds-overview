import C2.Control.Kernel

/-! One policy before the hidden initial state is realized. Finite-memory
catalogues are bounded explicitly; the core instance has one memory cell. -/
namespace C2.Control
open scoped BigOperators

/-- A literal finite table indexed only by observation and local memory. -/
abbrev LocalTable (o m a : Nat) := (Fin o × Fin m) → (Fin a × Fin m)

noncomputable def tableCode (p : LocalTable o m a) : List (Fin a × Fin m) :=
  ((Finset.univ : Finset (Fin o × Fin m)).toList).map p

noncomputable def allLocal (o m a : Nat) : List (LocalTable o m a) :=
  (Finset.univ : Finset (LocalTable o m a)).toList

theorem C2_T3_local_catalogue_complete (p : LocalTable o m a) : p∈allLocal o m a := by
  classical
  simp [allLocal]

theorem C2_T3_local_catalogue_card (o m a : Nat) :
    Fintype.card (LocalTable o m a)=(a*m)^(o*m) := by
  simp [LocalTable,Fintype.card_fun]

theorem C2_T3_local_information (p : LocalTable o m a)
    (q : X → Fin o × Fin m) (x y : X) (h:q x=q y) : p (q x)=p (q y) := by rw [h]

def Works [DecidableEq S] [DecidableEq M] (G : P → System S M) (I : List S) (p : P) : Prop :=
  ∀ s,s∈I → kernel (G p) s=true

def worksBool [DecidableEq S] [DecidableEq M] (G : P → System S M) (I : List S) (p : P) : Bool :=
  I.all (kernel (G p))

theorem works_iff [DecidableEq S] [DecidableEq M] (G : P → System S M) (I : List S) (p : P) :
    worksBool G I p=true ↔ Works G I p := by simp [worksBool,Works,List.all_eq_true]

/-- Actual first-passing scan. A supplied list is not presumed complete. -/
def select [DecidableEq S] [DecidableEq M] (G : P → System S M) (I : List S) : List P → Option P
  | []=>none
  | p::ps=>if worksBool G I p then some p else select G I ps

theorem C2_T3_selection_sound [DecidableEq S] [DecidableEq M] (G : P → System S M)
    (I : List S) (ps : List P) (p : P) (h:select G I ps=some p) : p∈ps ∧ Works G I p := by
  induction ps with
  | nil=>simp [select] at h
  | cons q qs ih=>
    simp only [select] at h
    split at h
    · rename_i hq
      have he : q = p := Option.some.inj h
      subst p
      exact ⟨by simp,(works_iff G I q).mp hq⟩
    · obtain ⟨hm,hw⟩:=ih h
      exact ⟨List.mem_cons_of_mem _ hm,hw⟩

theorem C2_T3_selection_none [DecidableEq S] [DecidableEq M] (G : P → System S M)
    (I : List S) (ps : List P) : select G I ps=none ↔ ∀ p,p∈ps → ¬Works G I p := by
  induction ps with
  | nil=>simp [select]
  | cons p ps ih=>
      simp only [select]
      by_cases h:worksBool G I p=true
      · simp [h,(works_iff G I p).mp h]
      · have hn:¬Works G I p := fun hp=>h ((works_iff G I p).mpr hp)
        simp [h,ih,hn]

theorem C2_T3_covered_negative [DecidableEq S] [DecidableEq M] (G : P → System S M)
    (I : List S) (ps : List P) (cover:∀ p,p∈ps) (h:select G I ps=none) : ∀ p,¬Works G I p :=
  fun p=>(C2_T3_selection_none G I ps).mp h p (cover p)

theorem C2_T3_same_policy_all_initial [DecidableEq S] [DecidableEq M] (G : P → System S M)
    (I : List S) (ps : List P) (p : P) (chosen:select G I ps=some p)
    (s t : S) (initial:s∈I) (ms : List M) (run:Path (G p) s ms t) : (G p).safe t=true :=
  (C2_T3_all_schedule_paths_safe (G p) run ((C2_T3_selection_sound G I ps p chosen).2 s initial)).2

/-- The actual canonical policies: all four two-entry Boolean tables. -/
def actualPolicies : List C2.Policy :=
  [⟨.cons 1 (.cons 0 .nil)⟩,⟨.cons 0 (.cons 0 .nil)⟩,
   ⟨.cons 0 (.cons 1 .nil)⟩,⟨.cons 1 (.cons 1 .nil)⟩]

theorem C2_T3_actual_policy_coverage (p : C2.Policy) : p∈actualPolicies := by
  rcases p with ⟨rows⟩
  cases rows with
  | cons a tail=>
    cases tail with
    | cons b tail=>
      cases tail
      fin_cases a <;> fin_cases b <;> simp [actualPolicies]

end C2.Control
