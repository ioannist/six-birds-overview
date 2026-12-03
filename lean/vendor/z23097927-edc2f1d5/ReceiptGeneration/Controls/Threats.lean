import ReceiptGeneration.Roles.NormalForm

namespace ReceiptGeneration.Controls.Threats
open ReceiptGeneration.Semantic ReceiptGeneration.Roles

/-- Literal tables from the unchanged two threat fixtures. -/
def table4 (a b c d : Fin 4) : Fin 4 → Fin 4 :=
  fun x => if x.val = 0 then a else if x.val = 1 then b else if x.val = 2 then c else d

def balanceUpdate : MapTable 4 4 := ⟨table4 1 0 3 2⟩
def energy (x : Fin 4) : Int := if x.val < 2 then 0 else 1

theorem balance_equation : ∀ x, energy (balanceUpdate.«at» x) = energy x := by decide

theorem balance_nonconstant : energy 0 ≠ energy 2 := by decide

theorem balance_normalized : (normalizeRequest (.balance 4 balanceUpdate energy)).meaning :=
  (normal_meaning _).mpr balance_equation

def badUpdate : MapTable 4 4 := ⟨table4 2 1 0 3⟩
theorem balance_failure : ¬ (Request.balance 4 badUpdate energy).truth := by
  intro h
  have h0 := h (0 : Fin 4)
  simp [badUpdate, table4, energy] at h0

def e : Fin 4 → Fin 4 := table4 2 3 2 3
def f : Fin 4 → Fin 4 := table4 0 1 1 0
def multiply (a b : Fin 4 → Fin 4) : Fin 4 → Fin 4 := fun x => b (a x)
def h : Fin 4 → Fin 4 := multiply e f
def k : Fin 4 → Fin 4 := multiply h h

theorem idempotent_generators : (∀ x, e (e x) = e x) ∧ (∀ x, f (f x) = f x) := by decide

theorem local_two_group :
    (∀ x, k (k x) = k x) ∧ (∀ x, h (h x) = k x) ∧
    (∀ x, k (h x) = h x) ∧ (∀ x, h (k x) = h x) ∧ h 0 ≠ k 0 := by decide

theorem local_swap : h 0 = 1 ∧ h 1 = 0 ∧ ∀ x, h x = 0 ∨ h x = 1 := by decide

/-- All nine generated actions, not only the two per-generator labels. -/
def element (i : Fin 9) : Fin 4 → Fin 4 :=
  match i.val with
  | 0 => table4 0 1 0 1
  | 1 => table4 0 1 1 0
  | 2 => table4 0 1 2 3
  | 3 => table4 1 0 0 1
  | 4 => table4 1 0 1 0
  | 5 => table4 2 3 2 3
  | 6 => table4 2 3 3 2
  | 7 => table4 3 2 2 3
  | _ => table4 3 2 3 2

def wordEval : List Bool → Fin 4 → Fin 4
  | [] => id
  | b::bs => multiply (if b then f else e) (wordEval bs)

def word (i : Fin 9) : List Bool :=
  match i.val with
  | 0 => [false,true,false,true]
  | 1 => [true]
  | 2 => []
  | 3 => [true,false,true]
  | 4 => [false,true]
  | 5 => [false]
  | 6 => [true,false]
  | 7 => [true,false,true,false]
  | _ => [false,true,false]

theorem element_witness : ∀ i : Fin 9, ∀ x, wordEval (word i) x = element i x := by decide

theorem multiplication_closed : ∀ i j : Fin 9, ∃ z : Fin 9,
    ∀ x, multiply (element i) (element j) x = element z x := by decide

theorem distinct_elements : ∀ i j : Fin 9, (∀ x, element i x = element j x) → i = j := by decide

theorem word_covered (w : List Bool) : ∃ i : Fin 9, ∀ x, wordEval w x = element i x := by
  induction w with
  | nil => exact ⟨2,by decide⟩
  | cons b bs ih =>
      obtain ⟨j,hj⟩ := ih
      cases b with
      | false =>
          obtain ⟨z,hz⟩ := multiplication_closed 5 j
          refine ⟨z,?_⟩
          intro x
          change wordEval bs (e x) = element z x
          rw [hj]
          exact hz x
      | true =>
          obtain ⟨z,hz⟩ := multiplication_closed 1 j
          refine ⟨z,?_⟩
          intro x
          change wordEval bs (f x) = element z x
          rw [hj]
          exact hz x

/-- Actual table normal forms retain every multiplication, so the local group
is representable in the admitted comparison class; no seventh obstruction is
inferred merely from emergent per-word behavior. -/
theorem cluster_table_roundtrip (i : Fin 9) :
    (normalizeObject (.function 4 4 ⟨element i⟩)).decode = .function 4 4 ⟨element i⟩ :=
  decode_normalizeObject _

theorem RG_T3_threats :
    (Request.balance 4 balanceUpdate energy).truth ∧
    h 0 = 1 ∧ h 1 = 0 ∧ h 0 ≠ k 0 :=
  ⟨balance_equation,(by decide),(by decide),(by decide)⟩

end ReceiptGeneration.Controls.Threats
