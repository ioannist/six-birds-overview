import B2.Induce
import Lean.Elab.Tactic.Omega

/-! Explicit finite coordinates for the reached image. The list is obtained by
scanning increasing nominal labels and keeping only reached labels. Duplicate
removal makes the finite-list inversion proof independent of range internals.
Unused nominal labels never become states. -/
namespace B2.Coordinates

def Unique [DecidableEq α] : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Unique xs

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

@[simp] theorem mem_dedup [DecidableEq α] (x : α) (xs : List α) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · rw [dedup, if_pos h, ih]
      constructor
      · exact List.mem_cons_of_mem a
      · intro hx
        rcases List.mem_cons.mp hx with he | ht
        · simpa only [he] using h
        · exact ht
    · simp only [dedup, if_neg h, List.mem_cons, ih]

theorem unique_dedup [DecidableEq α] (xs : List α) : Unique (dedup xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa [dedup, h] using ih
    · exact by simpa [dedup, h, Unique] using And.intro h ih

def «at» : (xs : List α) → Fin xs.length → α
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨j + 1, h⟩ => «at» xs ⟨j, by simpa using h⟩

theorem at_mem (xs : List α) (i : Fin xs.length) : «at» xs i ∈ xs := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change x ∈ x :: xs
      simp
    · exact List.mem_cons_of_mem x (ih j)

def locate [DecidableEq α] : (xs : List α) → (x : α) → x ∈ xs → Fin xs.length
  | [], _, h => False.elim (by simpa using h)
  | a :: xs, x, h =>
      if e : x = a then ⟨0, Nat.zero_lt_succ _⟩ else
        let j := locate xs x (by rcases List.mem_cons.mp h with h | h; exact False.elim (e h); exact h)
        ⟨j.val + 1, by simpa using Nat.succ_lt_succ j.isLt⟩

theorem at_locate [DecidableEq α] (xs : List α) (x : α) (h : x ∈ xs) :
    «at» xs (locate xs x h) = x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases e : x = a
    · subst x
      simp only [locate, dif_pos rfl]
      rfl
    · simp [locate, «at», e, ih]

theorem at_injective [DecidableEq α] (xs : List α) (hu : Unique xs)
    (i j : Fin xs.length) (h : «at» xs i = «at» xs j) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    rcases hu with ⟨hn, ht⟩
    revert h
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _; rfl
      · intro h
        have e : a = «at» xs j' := by simpa [«at»] using h
        exact False.elim (hn (e.symm ▸ at_mem xs j'))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        have e : «at» xs i' = a := by simpa [«at»] using h
        exact False.elim (hn (e ▸ at_mem xs i'))
      · intro h
        exact congrArg Fin.succ (ih ht i' j' (by simpa [«at»] using h))

def listedCarrier [DecidableEq α] (xs : List α) (hu : Unique xs) :
    FiniteCarrier {x : α // x ∈ xs} where
  size := xs.length
  decode := fun i => ⟨«at» xs i, at_mem xs i⟩
  encode := fun x => locate xs x.val x.property
  decode_encode := by intro x; apply Subtype.ext; exact at_locate xs x.val x.property
  encode_decode := by
    intro i
    exact at_injective xs hu _ _ (at_locate xs («at» xs i) (at_mem xs i))

def reachedLabels {X : Type} (E : FiniteCarrier X) {k : Nat} (q : X → Fin k) : List (Fin k) :=
  dedup ((List.finRange k).filter (fun b => decide (∃ j : Fin E.size, q (E.decode j) = b)))

theorem mem_reachedLabels {X : Type} (E : FiniteCarrier X) {k : Nat}
    (q : X → Fin k) (b : Fin k) : b ∈ reachedLabels E q ↔ ∃ x, q x = b := by
  simp only [reachedLabels, mem_dedup, List.mem_filter]
  constructor
  · rintro ⟨_, hb⟩
    rcases of_decide_eq_true hb with ⟨j, hj⟩
    exact ⟨E.decode j, hj⟩
  · rintro ⟨x, hx⟩
    refine ⟨by simp, ?_⟩
    have he : ∃ j : Fin E.size, q (E.decode j) = b :=
      ⟨E.encode x, by simpa [E.decode_encode] using hx⟩
    simp [he]

def imageCarrier {X : Type} (E : FiniteCarrier X) {k : Nat} (q : X → Fin k) :
    FiniteCarrier (Induction.Image q) where
  size := (reachedLabels E q).length
  decode := fun i => ⟨«at» (reachedLabels E q) i,
    (mem_reachedLabels E q _).mp (at_mem _ i)⟩
  encode := fun x => locate (reachedLabels E q) x.val ((mem_reachedLabels E q _).mpr x.property)
  decode_encode := by intro x; apply Subtype.ext; exact at_locate _ _ _
  encode_decode := by
    intro i
    apply at_injective _ (unique_dedup _)
    exact at_locate _ _ _

/-- Coordinate transport is compile-time semantics, not the runtime evaluator. -/
def presentation {σ : Signature} {X : Type} (E : FiniteCarrier X) (S : System σ X) : Presentation σ where
  states := E.size
  system := {
    step := fun a c => (S.step a (E.decode c)).map E.encode
    read := fun i c => S.read i (E.decode c) }

theorem local_step {σ : Signature} {X : Type} (E : FiniteCarrier X)
    (S : System σ X) (a : σ.Command) (c : Fin E.size) :
    ((presentation E S).system.step a c).map E.decode = S.step a (E.decode c) := by
  cases h : S.step a (E.decode c) <;> simp [presentation, h, E.decode_encode]

theorem local_read {σ : Signature} {X : Type} (E : FiniteCarrier X)
    (S : System σ X) (i : σ.Observation) (c : Fin E.size) :
    (presentation E S).system.read i c = S.read i (E.decode c) := rfl

end B2.Coordinates
