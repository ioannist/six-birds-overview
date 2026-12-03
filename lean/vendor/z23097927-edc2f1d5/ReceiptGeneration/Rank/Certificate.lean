import ReceiptGeneration.Rank.Basis

namespace ReceiptGeneration.Rank
open Finite

/-- Safe indexed lookup; its membership fact is proved locally. -/
def pick {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, k+1 => pick xs k

theorem pick_mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : pick xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => simp [pick] at h
  | cons a xs ih =>
      cases i with
      | zero => simp [pick] at h; subst x; exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem a (ih h)

def runOne {n a : Nat} (P : Problem n a) (known : List (Fin n)) (i : Nat) : List (Fin n) :=
  match pick P.rules i with
  | none => known
  | some r => if r.inputs.all (fun x => decide (x ∈ known)) then known ++ [r.output] else known

def replay {n a : Nat} (P : Problem n a) (known : List (Fin n)) : List Nat → List (Fin n)
  | [] => known
  | i::is => replay P (runOne P known i) is

theorem runOne_sound {n a : Nat} (P : Problem n a) (B : List (Fin a))
    (known : List (Fin n)) (i : Nat)
    (h : ∀ x, x ∈ known → Closure P.grammar (fun y => y ∈ P.initial B) x) :
    ∀ x, x ∈ runOne P known i → Closure P.grammar (fun y => y ∈ P.initial B) x := by
  cases he : pick P.rules i with
  | none => simpa [runOne, he] using h
  | some r =>
      simp only [runOne, he]
      split
      next hr =>
        intro x hx
        have hh : x ∈ known ∨ x = r.output := by simpa only [List.mem_append,List.mem_singleton] using hx
        rcases hh with hx | rfl
        · exact h x hx
        · have rm : r ∈ P.rules := pick_mem he
          apply closure_closed P.grammar (fun y => y ∈ P.initial B) ⟨r,rm⟩ True.intro
          intro j
          apply h
          have hj := (List.all_eq_true.mp hr) _ (List.get_mem r.inputs j)
          exact of_decide_eq_true hj
      next _ => exact h

theorem replay_sound {n a : Nat} (P : Problem n a) (B : List (Fin a))
    (known : List (Fin n)) (trace : List Nat)
    (h : ∀ x, x ∈ known → Closure P.grammar (fun y => y ∈ P.initial B) x) :
    ∀ x, x ∈ replay P known trace → Closure P.grammar (fun y => y ∈ P.initial B) x := by
  induction trace generalizing known with
  | nil => exact h
  | cons i is ih => exact ih _ (runOne_sound P B known i h)

def upperCheck {n a : Nat} (P : Problem n a) (B : List (Fin a)) (trace : List Nat) : Bool :=
  P.target.all (fun x => decide (x ∈ replay P (P.initial B) trace))

theorem upperCheck_sound {n a : Nat} (P : Problem n a) (B : List (Fin a)) (trace : List Nat)
    (h : upperCheck P B trace = true) : P.Generates B := by
  intro x hx
  apply replay_sound P B (P.initial B) trace
    (fun y hy => closure_extensive P.grammar _ y hy)
  exact of_decide_eq_true ((List.all_eq_true.mp h) x hx)

def invariantCheck {n a : Nat} (P : Problem n a) (K : List (Fin n)) : Bool :=
  P.native.all (fun x => decide (x ∈ K)) &&
  P.rules.all (fun r => !(r.inputs.all (fun x => decide (x ∈ K))) || decide (r.output ∈ K))

def provisionCheck {n a : Nat} (P : Problem n a) (K : List (Fin n)) (i : Fin a) : Bool :=
  (P.provides i).all (fun x => decide (x ∈ K))

theorem invariantCheck_native {n a : Nat} {P : Problem n a} {K : List (Fin n)}
    (h : invariantCheck P K = true) : ∀ x, x ∈ P.native → x ∈ K := by
  have hh := h
  simp only [invariantCheck, Bool.and_eq_true] at hh
  have hn := hh.1
  intro x hx
  exact of_decide_eq_true ((List.all_eq_true.mp hn) x hx)

theorem invariantCheck_closed {n a : Nat} {P : Problem n a} {K : List (Fin n)}
    (h : invariantCheck P K = true) : RuleClosed P.grammar (fun x => x ∈ K) := by
  have hh := h
  simp only [invariantCheck, Bool.and_eq_true] at hh
  have hr := hh.2
  intro r _ hp
  have row := (List.all_eq_true.mp hr) r.val r.property
  have pre : r.val.inputs.all (fun x => decide (x ∈ K)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    have hxi := hp i
    have hxK : x ∈ K := hi ▸ hxi
    simpa only [decide_eq_true_eq] using hxK
  simp only [pre,Bool.not_true,Bool.false_or,decide_eq_true_eq] at row
  exact row

theorem provisionCheck_sound {n a : Nat} {P : Problem n a} {K : List (Fin n)} {i : Fin a}
    (h : provisionCheck P K i = true) : ∀ x, x ∈ P.provides i → x ∈ K := by
  intro x hx
  exact of_decide_eq_true ((List.all_eq_true.mp h) x hx)

theorem invariant_excludes {n a : Nat} (P : Problem n a) (K : List (Fin n))
    (check : invariantCheck P K = true) (B : List (Fin a))
    (provisions : ∀ i, i ∈ B → provisionCheck P K i = true)
    (x : Fin n) (target : x ∈ P.target) (missing : x ∉ K) : ¬ P.Generates B := by
  intro h
  apply missing
  apply RG_T1_least P.grammar (fun y => y ∈ P.initial B)
    (X := fun y => y ∈ K) ?_ (invariantCheck_closed check) x (h x target)
  intro y hy
  have hi : y ∈ P.native ∨ y ∈ B.flatMap P.provides := by
    simpa only [Problem.initial,List.mem_append] using hy
  rcases hi with hn | hp
  · exact invariantCheck_native check y hn
  · obtain ⟨i,hib,hyi⟩ := List.mem_flatMap.mp hp
    exact provisionCheck_sound (provisions i hib) y hyi

end ReceiptGeneration.Rank
