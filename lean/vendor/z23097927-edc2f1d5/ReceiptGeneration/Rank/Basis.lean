import ReceiptGeneration.Finite

namespace ReceiptGeneration.Rank
open Finite

/-- The admitted provider type is supplied, never the six source-role names. -/
structure Problem (n a : Nat) where
  rules : List (GroundRule n)
  native : List (Fin n)
  provides : Fin a → List (Fin n)
  target : List (Fin n)

def Problem.grammar {n a : Nat} (P : Problem n a) : RuleGrammar (Fin n) :=
  (Model.mk (fun _ => false) P.rules).grammar

def Problem.initial {n a : Nat} (P : Problem n a) (B : List (Fin a)) : List (Fin n) :=
  P.native ++ B.flatMap P.provides

def Problem.Generates {n a : Nat} (P : Problem n a) (B : List (Fin a)) : Prop :=
  ∀ x, x ∈ P.target → Closure P.grammar (fun x => x ∈ P.initial B) x

/-- Duplicates cannot improve a minimum; canonical enumerated bases are lists
without repetitions when the input provider enumeration has no repetitions. -/
structure ExactRank {n a : Nat} (P : Problem n a) (k : Nat) where
  basis : List (Fin a)
  size_eq : basis.length = k
  generates : P.Generates basis
  lower : ∀ B, P.Generates B → k ≤ B.length

inductive Selection {α : Type} : List α → List α → Prop where
  | nil : Selection [] []
  | skip {a xs ys} : Selection xs ys → Selection (a::xs) ys
  | take {a xs ys} : Selection xs ys → Selection (a::xs) (a::ys)

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::xs => subsets xs ++ (subsets xs).map (fun ys => a::ys)

theorem mem_subsets_iff {α : Type} (xs ys : List α) :
    ys ∈ subsets xs ↔ Selection xs ys := by
  induction xs generalizing ys with
  | nil =>
      constructor
      · intro h
        have h' : ys = [] := by simpa [subsets] using h
        subst ys
        exact .nil
      · intro h
        cases h
        simp [subsets]
  | cons a xs ih =>
      constructor
      · intro h
        simp only [subsets,List.mem_append,List.mem_map] at h
        rcases h with h | ⟨zs,hz,hEq⟩
        · exact .skip ((ih ys).mp h)
        · subst ys
          exact .take ((ih zs).mp hz)
      · intro h
        cases h with
        | skip h => exact List.mem_append_left _ ((ih _).mpr h)
        | take h =>
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨_,(ih _).mpr h,rfl⟩

theorem filter_selection {α : Type} (p : α → Bool) (xs : List α) :
    Selection xs (xs.filter p) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
      cases h : p a <;> simp [List.filter,h]
      · exact .skip ih
      · exact .take ih

/-- This enumerator covers every predicate-selected subset, not only sextuples. -/
def generatingSubsets {n a : Nat} (P : Problem n a)
    [DecidablePred P.Generates] : List (List (Fin a)) :=
  (subsets (List.finRange a)).filter (fun B => decide (P.Generates B))

theorem RG_T4_basis {n a : Nat} (P : Problem n a) [DecidablePred P.Generates]
    (B : List (Fin a)) :
    B ∈ generatingSubsets P ↔ Selection (List.finRange a) B ∧ P.Generates B := by
  simp [generatingSubsets,mem_subsets_iff]

theorem predicate_basis_covered {n a : Nat} (P : Problem n a)
    [DecidablePred P.Generates] (b : Fin a → Bool)
    (h : P.Generates ((List.finRange a).filter b)) :
    (List.finRange a).filter b ∈ generatingSubsets P :=
  (RG_T4_basis P _).mpr ⟨filter_selection b _,h⟩

end ReceiptGeneration.Rank
