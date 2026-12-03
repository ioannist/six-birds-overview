import LadderCompose.Stochastic

/-! C1 finite row compiler. P4 owns the rational stochastic algebra.
The new part is a terminating cumulative selector and its exact weight count.
No probability law for an external ticket provider is inferred from execution. -/
namespace C1
open scoped BigOperators

namespace Weighted
variable {α : Type} [DecidableEq α]

abbrev Cells (α : Type) := List (α × Nat)

def total : Cells α → Nat
  | [] => 0
  | (_,n)::xs => n + total xs

def expand : Cells α → List α
  | [] => []
  | (a,n)::xs => List.replicate n a ++ expand xs

def lookup : List α → Nat → Option α
  | [], _ => none
  | a::_, 0 => some a
  | _::xs, n+1 => lookup xs n

/-- The executable selector skips zero cells and subtracts reached weights. -/
def select : Cells α → Nat → Option α
  | [], _ => none
  | (a,n)::xs, t => if t < n then some a else select xs (t-n)

def weight (a : α) : Cells α → Nat
  | [] => 0
  | (b,n)::xs => (if b=a then n else 0) + weight a xs

def count (a : α) : List α → Nat
  | [] => 0
  | b::xs => (if b=a then 1 else 0) + count a xs

@[simp] theorem expand_length (xs : Cells α) : (expand xs).length = total xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; simp [expand,total,ih]

@[simp] theorem count_append (a : α) (xs ys : List α) :
    count a (xs++ys) = count a xs + count a ys := by
  induction xs with
  | nil => simp [count]
  | cons b xs ih => simp [count,ih,Nat.add_assoc]

@[simp] theorem count_replicate (a b : α) (n : Nat) :
    count a (List.replicate n b) = if b=a then n else 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [List.replicate_succ, count, ih]
    by_cases h : b=a
    · subst b; simp [Nat.add_comm]
    · simp [h]

@[simp] theorem count_expand (a : α) (xs : Cells α) :
    count a (expand xs) = weight a xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; simp [expand,weight,ih]

 theorem lookup_append (xs ys : List α) (t : Nat) :
    lookup (xs++ys) t = if t < xs.length then lookup xs t else lookup ys (t-xs.length) := by
  induction xs generalizing t with
  | nil => simp [lookup]
  | cons a xs ih =>
    cases t with
    | zero => simp [lookup]
    | succ t => simpa [lookup,Nat.succ_lt_succ_iff] using ih t

 theorem lookup_replicate (a : α) (n t : Nat) (h : t<n) :
    lookup (List.replicate n a) t = some a := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero => simp [lookup,List.replicate_succ]
    | succ t => simpa [lookup,List.replicate_succ] using ih t (by omega)

 theorem select_expand (xs : Cells α) (t : Nat) :
    select xs t = lookup (expand xs) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,n⟩
    rw [select,expand,lookup_append]
    by_cases h : t<n
    · simp [h,lookup_replicate a n t h]
    · simp [h,ih]

 theorem lookup_defined (xs : List α) (t : Nat) :
    (∃ a, lookup xs t = some a) ↔ t<xs.length := by
  induction xs generalizing t with
  | nil => simp [lookup]
  | cons a xs ih =>
    cases t with
    | zero => simp [lookup]
    | succ t => simpa [lookup] using ih t

 theorem select_defined (xs : Cells α) (t : Nat) :
    (∃ a, select xs t = some a) ↔ t<total xs := by
  rw [select_expand,lookup_defined,expand_length]

 theorem count_indices (xs : List α) (a : α) :
    (∑ k : Fin xs.length, if lookup xs k.val = some a then 1 else 0) = count a xs := by
  induction xs with
  | nil => simp [count]
  | cons b xs ih =>
    rw [show (b::xs).length = xs.length+1 from rfl, Fin.sum_univ_succ]
    simpa [lookup, count] using ih

/-- Every ticket belongs to one reached interval; duplicate labels add weights. -/
theorem C1_T1_ticket_histogram (xs : Cells α) (a : α) :
    (∑ t : Fin (total xs), if select xs t.val = some a then 1 else 0) = weight a xs := by
  rw [← expand_length]
  simpa only [select_expand, count_expand] using count_indices (expand xs) a

 theorem total_weights [Fintype α] (xs : Cells α) :
    (∑ a : α, weight a xs) = total xs := by
  induction xs with
  | nil => simp [weight,total]
  | cons p xs ih =>
    rcases p with ⟨b,n⟩
    simp [weight,total,Finset.sum_add_distrib,ih]

 theorem selected_weight_positive (xs : Cells α) (t : Nat) (a : α)
    (h : select xs t=some a) : 0<weight a xs := by
  induction xs generalizing t with
  | nil => simp [select] at h
  | cons cell xs ih =>
    rcases cell with ⟨b,n⟩
    by_cases ht : t<n
    · have he : b=a := by simpa [select,ht] using h
      subst b
      have hn : 0 < n := by omega
      have hp : 0 < n + weight a xs := by omega
      simpa [weight] using hp
    · have hh : select xs (t-n)=some a := by simpa [select,ht] using h
      have hp:=ih (t-n) hh
      by_cases hba : b=a
      · simp [weight,hba]; omega
      · simpa [weight,hba] using hp

structure Row (α : Type) where
  cells : Cells α
  positive : 0 < total cells

namespace Row
variable [Fintype α]

def law (r : Row α) (a : α) : Rat := (weight a r.cells : Rat) / (total r.cells : Rat)

 theorem law_nonnegative (r : Row α) (a : α) : 0 ≤ r.law a := by
  unfold law
  positivity

 theorem law_normalized (r : Row α) : (∑ a : α, r.law a) = 1 := by
  have hd : (total r.cells : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt r.positive)
  simp only [law,← Finset.sum_div]
  rw [← Nat.cast_sum,total_weights]
  exact div_self hd

/-- P4 is used as supplied: this is an actual rectangular stochastic kernel. -/
def kernel {β : Type} (r : β → Row α) : LadderCompose.StochasticKernel β α where
  val := fun b a => (r b).law a
  nonnegative := fun b a => law_nonnegative (r b) a
  row_mass_one := fun b => law_normalized (r b)

 theorem C1_T1_exact_law (r : Row α) (a : α) :
    ((∑ t : Fin (total r.cells), if select r.cells t.val = some a then 1 else 0 : Nat) : Rat)
      / total r.cells = r.law a := by
  rw [C1_T1_ticket_histogram]
  rfl

 theorem no_out_of_range_leaf (r : Row α) (t : Fin (total r.cells)) :
    ∃ a, select r.cells t.val = some a := (select_defined _ _).mpr t.isLt

/-- A deterministic value retains a mass-one row; no random read is necessary. -/
def point (a : α) : Row α := ⟨[(a,1)],by simp [total]⟩

@[simp] theorem point_law (a b : α) : (point a).law b = if b=a then 1 else 0 := by
  by_cases h : b=a
  · subst b; simp [law,point,weight,total]
  · have ha : ¬a=b := fun hab => h hab.symm
    simp [law,point,weight,total,h,ha]

end Row
end Weighted
end C1
