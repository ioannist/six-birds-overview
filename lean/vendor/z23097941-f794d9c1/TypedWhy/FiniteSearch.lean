import TypedWhy.Basic
import Lean.Elab.Tactic.Omega
namespace TypedWhy
universe u

/-- A scan returns actual data, or a proof about every element of its input. -/
inductive ListSearch {A : Type u} (p : A → Prop) (xs : List A) : Type u where
  | found (value : A) (member : value ∈ xs) (holds : p value)
  | absent (no : ∀ a, a ∈ xs → ¬ p a)

def searchList {A : Type u} (p : A → Prop) [DecidablePred p] :
    (xs : List A) → ListSearch p xs
  | [] => .absent (by intro a ha; cases ha)
  | a :: xs =>
    if h : p a then .found a (by simp) h else
      match searchList p xs with
      | .found b hb hp => .found b (by simp [hb]) hp
      | .absent hn => .absent (by
          intro b hb hp
          rcases List.mem_cons.mp hb with he | ht
          · subst b; exact h hp
          · exact hn b ht hp)

def FiniteCarrier.elements {A : Type u} (F : FiniteCarrier A) : List A :=
  (List.finRange F.size).map F.decode

theorem FiniteCarrier.mem_elements {A : Type u} (F : FiniteCarrier A) (a : A) :
    a ∈ F.elements := by
  apply List.mem_map.mpr
  exact ⟨F.encode a, by simp, F.decode_encode a⟩

def FiniteCarrier.decEq {A : Type u} (F : FiniteCarrier A) : DecidableEq A :=
  fun a b => if h : F.encode a = F.encode b then
    isTrue (by simpa only [F.decode_encode] using congrArg F.decode h)
  else isFalse (fun e => h (congrArg F.encode e))

inductive FiniteSearch {A : Type u} (p : A → Prop) : Type u where
  | found (value : A) (holds : p value)
  | absent (no : ∀ a, ¬ p a)

def searchFinite {A : Type u} (F : FiniteCarrier A)
    (p : A → Prop) [DecidablePred p] : FiniteSearch p :=
  match searchList p F.elements with
  | .found a _ h => .found a h
  | .absent h => .absent (fun a => h a (F.mem_elements a))

/-- Computed Boolean predicates, avoiding quantification over infinite ambient sorts. -/
def listAll {A : Type u} (xs : List A) (p : A → Bool) : Bool := xs.all p

theorem listAll_spec {A : Type u} (xs : List A) (p : A → Bool) :
    listAll xs p = true ↔ ∀ a, a ∈ xs → p a = true := by
  simp [listAll, List.all_eq_true]

def countTrue {A : Type u} : List A → (A → Bool) → Nat
  | [], _ => 0
  | a :: xs, p => (if p a then 1 else 0) + countTrue xs p

theorem countTrue_le_length {A : Type u} (xs : List A) (p : A → Bool) :
    countTrue xs p ≤ xs.length := by
  induction xs with
  | nil => simp [countTrue]
  | cons a xs ih => cases h : p a <;> simp [countTrue, h] at * <;> omega

theorem countTrue_mono {A : Type u} (xs : List A) (p q : A → Bool)
    (h : ∀ a, a ∈ xs → p a = true → q a = true) :
    countTrue xs p ≤ countTrue xs q := by
  revert h
  induction xs with
  | nil => intro _; simp [countTrue]
  | cons a xs ih =>
    intro h
    have ht := ih (fun b hb => h b (by simp [hb]))
    have hh := h a (by simp)
    cases hp : p a <;> cases hq : q a <;>
      simp [countTrue, hp, hq] at * <;> omega

theorem countTrue_strict {A : Type u} (xs : List A) (p q : A → Bool)
    (h : ∀ a, a ∈ xs → p a = true → q a = true)
    (w : ∃ a, a ∈ xs ∧ p a = false ∧ q a = true) :
    countTrue xs p < countTrue xs q := by
  revert h w
  induction xs with
  | nil => intro _ w; obtain ⟨a, ha, _⟩ := w; cases ha
  | cons a xs ih =>
    intro h w
    have ht := countTrue_mono xs p q (fun b hb => h b (by simp [hb]))
    have hh := h a (by simp)
    obtain ⟨b, hb, hp, hq⟩ := w
    rcases List.mem_cons.mp hb with he | hb
    · subst b; simp [countTrue, hp, hq]; omega
    · have hs := ih (fun c hc => h c (by simp [hc])) ⟨b,hb,hp,hq⟩
      cases hp' : p a <;> cases hq' : q a <;>
        simp [countTrue, hp', hq'] at * <;> omega

theorem countTrue_positive {A : Type u} (xs : List A) (p : A → Bool)
    {a : A} (ha : a ∈ xs) (hp : p a = true) : 0 < countTrue xs p := by
  revert ha
  induction xs with
  | nil => intro ha; cases ha
  | cons b xs ih =>
    intro ha
    rcases List.mem_cons.mp ha with he | ht
    · subst b
      simp [countTrue, hp]
      omega
    · have z := ih ht
      cases h : p b <;> simp [countTrue, h] <;> omega
end TypedWhy
