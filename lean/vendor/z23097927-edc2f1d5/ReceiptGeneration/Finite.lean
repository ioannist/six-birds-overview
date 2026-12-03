import ReceiptGeneration.Formation

namespace ReceiptGeneration.Finite

structure GroundRule (n : Nat) where
  inputs : List (Fin n)
  output : Fin n
  source : SourceRef
  deriving DecidableEq

structure Model (n : Nat) where
  seeds : Fin n → Bool
  rules : List (GroundRule n)

def Model.grammar {n : Nat} (M : Model n) : RuleGrammar (Fin n) where
  Token := {r : GroundRule n // r ∈ M.rules}
  inputs := fun r => r.val.inputs
  output := fun r => r.val.output
  allowed := fun _ => True
  origin := fun r => r.val.source

def step {n : Nat} (M : Model n) (known : Fin n → Bool) (x : Fin n) : Bool :=
  known x || M.rules.any (fun r => decide (r.output = x) && r.inputs.all known)

def stages {n : Nat} (M : Model n) : Nat → Fin n → Bool
  | 0 => M.seeds
  | k+1 => step M (stages M k)

/-- A complete finite state has at most n additions; source bridge proves that
n semantic rounds suffice. This executable does not enumerate proof histories. -/
def solve {n : Nat} (M : Model n) : Fin n → Bool := stages M n

theorem all_iff_get {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ i : Fin xs.length, p (xs.get i) = true := by
  constructor
  · intro h i
    exact (List.all_eq_true.mp h) _ (List.get_mem _ _)
  · intro h
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    simpa only [hi] using h i

theorem step_iff {n : Nat} (M : Model n) (s : Fin n → Bool) (x : Fin n) :
    step M s x = true ↔ s x = true ∨
      ∃ r : M.grammar.Token, M.grammar.output r = x ∧
        ∀ i : Fin (M.grammar.inputs r).length, s ((M.grammar.inputs r).get i) = true := by
  simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hx | ⟨r,hm,ho,hp⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨r,hm⟩,ho,(all_iff_get r.inputs s).mp hp⟩
  · rintro (hx | ⟨r,ho,hp⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨r.val,r.property,ho,(all_iff_get r.val.inputs s).mpr hp⟩

theorem stages_reflect {n : Nat} (M : Model n) (k : Nat) (x : Fin n) :
    stages M k x = true ↔ Stage M.grammar (fun z => M.seeds z = true) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [stages, step_iff]
      change (_ ∨ _) ↔ (_ ∨ ∃ r, True ∧ _ ∧ _)
      constructor
      · rintro (hx | ⟨r,ho,hp⟩)
        · exact Or.inl ((ih x).mp hx)
        · exact Or.inr ⟨r,True.intro,ho,fun i => (ih _).mp (hp i)⟩
      · rintro (hx | ⟨r,_,ho,hp⟩)
        · exact Or.inl ((ih x).mpr hx)
        · exact Or.inr ⟨r,ho,fun i => (ih _).mpr (hp i)⟩

theorem solver_sound {n : Nat} (M : Model n) (x : Fin n) (h : solve M x = true) :
    Closure M.grammar (fun z => M.seeds z = true) x :=
  ⟨n,(stages_reflect M n x).mp h⟩

end ReceiptGeneration.Finite
