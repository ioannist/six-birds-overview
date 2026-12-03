import SixBirdsNeedles.Terminology

/-!
A concrete repair candidate for AOR completion: finite implication rules on
a fixed universe of records. This proves a least completion, thin reflection,
and directed-union colimits for this declared category. It does not identify
the paper's changing carriers or existential semantic fillers with this model.
-/
namespace SixBirdsNeedles.AOR.RuleClosure

universe u v w

structure RuleSystem (Fact : Type u) (Rule : Type v) where
  premises : Rule → List Fact
  conclusion : Rule → Fact

def Below {Fact : Type u} (S T : Fact → Prop) : Prop := ∀ x, S x → T x

def Closed {Fact : Type u} {Rule : Type v} (R : RuleSystem Fact Rule)
    (S : Fact → Prop) : Prop :=
  ∀ r, (∀ x, x ∈ R.premises r → S x) → S (R.conclusion r)

/-- Intersection of all closed extensions of the seed. -/
def completion {Fact : Type u} {Rule : Type v} (R : RuleSystem Fact Rule)
    (S : Fact → Prop) : Fact → Prop :=
  fun x => ∀ T, Below S T → Closed R T → T x

variable {Fact : Type u} {Rule : Type v} (R : RuleSystem Fact Rule)

theorem seed_le_completion (S : Fact → Prop) : Below S (completion R S) := by
  intro x hx T hST _
  exact hST x hx

theorem completion_closed (S : Fact → Prop) : Closed R (completion R S) := by
  intro r hPrem T hST hT
  exact hT r (fun x hx => hPrem x hx T hST hT)

theorem completion_le {S T : Fact → Prop} (hST : Below S T) (hT : Closed R T) :
    Below (completion R S) T := by
  intro x hx
  exact hx T hST hT

theorem completion_monotone {S T : Fact → Prop} (hST : Below S T) :
    Below (completion R S) (completion R T) := by
  exact completion_le R (fun x hx => seed_le_completion R T x (hST x hx))
    (completion_closed R T)

theorem completion_idempotent (S : Fact → Prop) :
    completion R (completion R S) = completion R S := by
  funext x
  apply propext
  constructor
  · exact completion_le R (fun _ h => h) (completion_closed R S) x
  · exact seed_le_completion R (completion R S) x

/-- Universal property in the inclusion (thin) category. -/
theorem reflection {S T : Fact → Prop} (hT : Closed R T) :
    Below (completion R S) T ↔ Below S T := by
  constructor
  · intro h x hx
    exact h x (seed_le_completion R S x hx)
  · intro h
    exact completion_le R h hT

/-- Rules preserving a semantic interpretation cannot create a false record. -/
theorem completion_sound {S Truth : Fact → Prop}
    (hSeed : Below S Truth) (hRules : Closed R Truth) :
    Below (completion R S) Truth := completion_le R hSeed hRules

/-- A semantic completion exists exactly when the least completion is sound. -/
theorem admissible_completion_iff {S Truth : Fact → Prop} :
    (∃ T, Below S T ∧ Closed R T ∧ Below T Truth) ↔
      Below (completion R S) Truth := by
  constructor
  · rintro ⟨T, hST, hT, hSound⟩ x hx
    exact hSound x (completion_le R hST hT x hx)
  · intro h
    exact ⟨completion R S, seed_le_completion R S, completion_closed R S, h⟩

def unionFamily {I : Type w} (S : I → Fact → Prop) : Fact → Prop :=
  fun x => ∃ i, S i x

def intersectionFamily {I : Type w} (S : I → Fact → Prop) : Fact → Prop :=
  fun x => ∀ i, S i x

theorem intersection_closed {I : Type w} (S : I → Fact → Prop)
    (hClosed : ∀ i, Closed R (S i)) : Closed R (intersectionFamily S) := by
  intro r hPrem i
  exact hClosed i r (fun x hx => hPrem x hx i)

theorem intersection_universal {I : Type w} (S : I → Fact → Prop) (T : Fact → Prop) :
    Below T (intersectionFamily S) ↔ ∀ i, Below T (S i) := by
  constructor
  · intro h i x hx
    exact h x hx i
  · intro h x hx i
    exact h i x hx

/-- Arbitrary joins of closed records are closure of their union. -/
theorem join_universal {I : Type w} (S : I → Fact → Prop)
    {T : Fact → Prop} (hT : Closed R T) :
    Below (completion R (unionFamily S)) T ↔ ∀ i, Below (S i) T := by
  rw [reflection R hT]
  constructor
  · intro h i x hx
    exact h x ⟨i, hx⟩
  · rintro h x ⟨i, hx⟩
    exact h i x hx

/-- Every finite collection in a nonempty directed union occurs at one stage. -/
theorem finite_at_one_stage {I : Type w} (base : I) (S : I → Fact → Prop)
    (hDir : ∀ i j, ∃ k, Below (S i) (S k) ∧ Below (S j) (S k))
    (xs : List Fact) (hxs : ∀ x, x ∈ xs → unionFamily S x) :
    ∃ i, ∀ x, x ∈ xs → S i x := by
  induction xs with
  | nil => exact ⟨base, by simp⟩
  | cons a xs ih =>
      obtain ⟨i, hi⟩ := hxs a (by simp)
      obtain ⟨j, hj⟩ := ih (fun x hx => hxs x (by simp [hx]))
      obtain ⟨k, hik, hjk⟩ := hDir i j
      refine ⟨k, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x
        exact hik a hi
      · exact hjk x (hj x h)

/-- Finitary rules commute with nonempty directed unions of closed records. -/
theorem directed_union_closed {I : Type w} (base : I) (S : I → Fact → Prop)
    (hDir : ∀ i j, ∃ k, Below (S i) (S k) ∧ Below (S j) (S k))
    (hClosed : ∀ i, Closed R (S i)) : Closed R (unionFamily S) := by
  intro r hPrem
  obtain ⟨i, hi⟩ := finite_at_one_stage base S hDir (R.premises r) hPrem
  exact ⟨i, hClosed i r hi⟩

/-- The directed union satisfies both the cocone and least-upper-bound laws.
Arrows are inclusions, hence unique; this is the thin-category colimit. -/
theorem directed_colimit {I : Type w} (base : I) (S : I → Fact → Prop)
    (hDir : ∀ i j, ∃ k, Below (S i) (S k) ∧ Below (S j) (S k))
    (hClosed : ∀ i, Closed R (S i)) :
    Closed R (unionFamily S) ∧
      (∀ i, Below (S i) (unionFamily S)) ∧
      (∀ T, (∀ i, Below (S i) T) → Below (unionFamily S) T) := by
  refine ⟨directed_union_closed R base S hDir hClosed, ?_, ?_⟩
  · intro i x hx
    exact ⟨i, hx⟩
  · rintro T h x ⟨i, hx⟩
    exact h i x hx

/-- Completion itself preserves nonempty directed unions. -/
theorem completion_directed_union {I : Type w} (base : I) (S : I → Fact → Prop)
    (hDir : ∀ i j, ∃ k, Below (S i) (S k) ∧ Below (S j) (S k)) :
    completion R (unionFamily S) = unionFamily (fun i => completion R (S i)) := by
  have hCompDir : ∀ i j, ∃ k,
      Below (completion R (S i)) (completion R (S k)) ∧
      Below (completion R (S j)) (completion R (S k)) := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hDir i j
    exact ⟨k, completion_monotone R hi, completion_monotone R hj⟩
  have hClosed := directed_union_closed R base (fun i => completion R (S i))
    hCompDir (fun i => completion_closed R (S i))
  have hSeed : Below (unionFamily S) (unionFamily (fun i => completion R (S i))) := by
    rintro x ⟨i, hx⟩
    exact ⟨i, seed_le_completion R (S i) x hx⟩
  funext x
  apply propext
  constructor
  · exact completion_le R hSeed hClosed x
  · rintro ⟨i, hx⟩
    exact completion_monotone R (fun y hy => ⟨i, hy⟩) x hx

/-- A nontrivial closure test: the single rule 0 → 1 cannot manufacture 2. -/
def oneRule : RuleSystem Nat Unit where
  premises := fun _ => [0]
  conclusion := fun _ => 1

theorem oneRule_adds_one : completion oneRule (fun n => n = 0) 1 := by
  apply completion_closed oneRule (fun n => n = 0) ()
  intro x hx
  have hx0 : x = 0 := by simpa [oneRule] using hx
  exact seed_le_completion oneRule _ x hx0

theorem oneRule_does_not_add_two : ¬ completion oneRule (fun n => n = 0) 2 := by
  intro h
  have hBound : Below (completion oneRule (fun n => n = 0)) (fun n => n ≤ 1) := by
    refine completion_sound oneRule (Truth := fun n => n ≤ 1) ?_ ?_
    · intro n hn
      omega
    · intro r _
      change 1 ≤ 1
      exact Nat.le_refl _
  have := hBound 2 h
  omega

/-- Nonconstant directed diagram: the first stage has 1, the second has 0 and 1. -/
def twoStage (i : Bool) (n : Nat) : Prop := n = 1 ∨ (i = true ∧ n = 0)

theorem twoStage_directed : ∀ i j, ∃ k,
    Below (twoStage i) (twoStage k) ∧ Below (twoStage j) (twoStage k) := by
  have hTop : ∀ i, Below (twoStage i) (twoStage true) := by
    intro i n hn
    rcases hn with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h.2⟩
  intro i j
  exact ⟨true, hTop i, hTop j⟩

theorem twoStage_closed : ∀ i, Closed oneRule (twoStage i) := by
  intro i r _
  exact Or.inl rfl

theorem twoStage_colimit_not_base :
    Closed oneRule (unionFamily twoStage) ∧
      unionFamily twoStage 0 ∧ ¬ twoStage false 0 := by
  refine ⟨directed_union_closed oneRule false twoStage twoStage_directed twoStage_closed,
    ⟨true, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  simp [twoStage]

end SixBirdsNeedles.AOR.RuleClosure
