import ToleranceDescent.Basic

/-!
Certified finite search. No default element, selector, or optimality certificate
is supplied. Every data witness is computed by traversing a finite list.
-/
namespace ToleranceDescent

/-- Either an actual listed witness or a proof that every listed value fails. -/
inductive ListSearchResult {A : Type} (p : A → Prop) (xs : List A) : Type where
  | found (value : A) (member : value ∈ xs) (valid : p value)
  | absent (rejects : ∀ value, value ∈ xs → ¬ p value)

/-- The first passing value in the supplied order. This order is policy data. -/
def searchList {A : Type} (p : A → Prop) [DecidablePred p] :
    (xs : List A) → ListSearchResult p xs
  | [] => .absent (by intro a ha; cases ha)
  | a :: xs =>
      if ha : p a then
        .found a (by simp) ha
      else
        match searchList p xs with
        | .found b hb hp => .found b (by simp only [List.mem_cons]; exact Or.inr hb) hp
        | .absent hn => .absent (by
            intro b hb hp
            rcases List.mem_cons.mp hb with hba | hbs
            · subst b
              exact ha hp
            · exact hn b hbs hp)

/-- Extract the computed witness; existence is used only to eliminate failure. -/
def selectListed {A : Type} (p : A → Prop) [DecidablePred p]
    (xs : List A) (hex : ∃ a, a ∈ xs ∧ p a) :
    {a : A // a ∈ xs ∧ p a} :=
  match searchList p xs with
  | .found a hm hp => ⟨a, hm, hp⟩
  | .absent hn => False.elim (by
      rcases hex with ⟨a, hm, hp⟩
      exact hn a hm hp)

/-- Decidability of bounded existence does not need an ambient finite type. -/
def listedExistsDecidable {A : Type} (p : A → Prop) [DecidablePred p]
    (xs : List A) : Decidable (∃ a, a ∈ xs ∧ p a) :=
  match searchList p xs with
  | .found a hm hp => isTrue ⟨a, hm, hp⟩
  | .absent hn => isFalse (by
      rintro ⟨a, hm, hp⟩
      exact hn a hm hp)

/-- A complete list, even with repeated entries, decides a universal predicate. -/
def coveredForallDecidable {A : Type} (xs : List A)
    (covers : ∀ a : A, a ∈ xs) (p : A → Prop) [DecidablePred p] :
    Decidable (∀ a : A, p a) :=
  match searchList (fun a => ¬ p a) xs with
  | .found a _ hnot => isFalse (fun hall => hnot (hall a))
  | .absent hn => isTrue (by
      intro a
      by_cases ha : p a
      · exact ha
      · exact False.elim (hn a (covers a) ha))

/-- A complete finite source enumeration decides pointwise source obligations. -/
def enumeratedForallDecidable {A : Type} (E : FiniteEnumeration A)
    (p : A → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  coveredForallDecidable E.elements E.complete p

/-- Computational erasure of the proof-bearing result, used by finite controls. -/
def searchValue {A : Type} (p : A → Prop) [DecidablePred p]
    (xs : List A) : Option A :=
  match searchList p xs with
  | .found a _ _ => some a
  | .absent _ => none

end ToleranceDescent
