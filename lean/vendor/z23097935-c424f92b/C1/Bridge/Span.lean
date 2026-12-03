import C1.Table

/-! Selected finite spans. P4 owns stochastic matrix algebra; Phase 1 owns the
integer interval selector. No choice of fiber law is extracted from a bare span. -/
namespace C1.Mediation
open C1 Weighted
open scoped BigOperators

inductive BridgeFault where
  | node (f : C1.Fault)
  | undeclaredAccess | emptyFiber | erased | badInput | badMemory | noInitial
  deriving DecidableEq, Repr, Fintype

structure Span (O M I : Type) where
  left : M → O
  right : M → I

abbrev Pick (Z M : Type) := Z × (BridgeFault ⊕ M)
abbrev Delivered (Z I : Type) := Z × (BridgeFault ⊕ I)

def decode (S : Span O M I) : Pick Z M → Delivered Z I
  | (z,.inl f) => (z,.inl f)
  | (z,.inr m) => (z,.inr (S.right m))

structure Selected (Z O M I : Type) [DecidableEq Z] [DecidableEq M] where
  span : Span O M I
  row : Z → O → Weighted.Row (Pick Z M)
  support : ∀ z o z' m, 0 < Weighted.weight (z',Sum.inr m) (row z o).cells → span.left m=o

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def mapCells (f : α → β) (xs : Weighted.Cells α) : Weighted.Cells β :=
  xs.map (fun p => (f p.1,p.2))

@[simp] theorem mapCells_nil (f : α → β) : mapCells f [] = [] := rfl

@[simp] theorem mapCells_cons (f : α → β) (p : α × Nat) (xs : Weighted.Cells α) :
    mapCells f (p :: xs) = (f p.1, p.2) :: mapCells f xs := rfl

@[simp] theorem total_map (f : α → β) (xs : Weighted.Cells α) :
    total (mapCells f xs)=total xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; simp only [mapCells_cons,total,ih]

def mapRow (f : α → β) (r : Weighted.Row α) : Weighted.Row β :=
  ⟨mapCells f r.cells,by simpa using r.positive⟩

 theorem select_map (f : α → β) (xs : Weighted.Cells α) (t : Nat) :
    select (mapCells f xs) t = (select xs t).map f := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih =>
    cases p
    simp only [mapCells_cons,select]
    split <;> simp_all

 theorem weight_map [Fintype α] (f : α → β) (xs : Weighted.Cells α) (b : β) :
    weight b (mapCells f xs)=∑ a : α, if f a=b then weight a xs else 0 := by
  induction xs with
  | nil => simp [mapCells,weight]
  | cons p xs ih =>
    rcases p with ⟨a,n⟩
    simp only [mapCells_cons,weight]
    rw [ih]
    have hdelta :
        (∑ x : α, if f x=b then (if a=x then n else 0) else 0) =
          if f a=b then n else 0 := by
      classical
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [Ne.symm hxa]
      · simp
    rw [← hdelta, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x = b <;> simp [hx]

 theorem mapRow_law [Fintype α] [Fintype β] (f : α → β) (r : Weighted.Row α) (b : β) :
    (mapRow f r).law b=∑ a : α, if f a=b then r.law a else 0 := by
  simp only [Weighted.Row.law,mapRow,total_map,weight_map,Nat.cast_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a=b <;> simp [h]

namespace Selected
variable {Z O M I : Type} [DecidableEq Z] [DecidableEq M] [DecidableEq I]
variable [Fintype Z] [Fintype M] [Fintype I]

def deliveredRow (B : Selected Z O M I) (z : Z) (o : O) : Weighted.Row (Delivered Z I) :=
  mapRow (decode B.span) (B.row z o)

def kernel (B : Selected Z O M I) : LadderCompose.StochasticKernel (Z × O) (Delivered Z I) :=
  Weighted.Row.kernel (fun p => B.deliveredRow p.1 p.2)

 theorem C1_T2_span_law (B : Selected Z O M I) (z : Z) (o : O) (y : Delivered Z I) :
    B.kernel (z,o) y=∑ a : Pick Z M, if decode B.span a=y then (B.row z o).law a else 0 :=
  mapRow_law _ _ _

 theorem C1_T2_selected_left (B : Selected Z O M I) (z : Z) (o : O) (t : Nat)
    (z' : Z) (m : M) (h : select (B.row z o).cells t=some (z',Sum.inr m)) :
    B.span.left m=o := B.support z o z' m (selected_weight_positive _ t _ h)

 theorem empty_fiber_no_success (B : Selected Z O M I) (z : Z) (o : O)
    (he : ∀ m, B.span.left m≠o) (t : Nat) (z' : Z) (m : M) :
    select (B.row z o).cells t≠some (z',Sum.inr m) := by
  intro h
  exact he m (C1_T2_selected_left B z o t z' m h)

 theorem C1_T2_ticket_decode (B : Selected Z O M I) (z : Z) (o : O) (t : Nat) :
    select (B.deliveredRow z o).cells t=(select (B.row z o).cells t).map (decode B.span) :=
  select_map _ _ _

theorem C1_T2_delivery_histogram (B : Selected Z O M I) (z : Z) (o : O)
    (y : Delivered Z I) :
    ((∑ t : Fin (total (B.row z o).cells),
      if (select (B.row z o).cells t.val).map (decode B.span)=some y then 1 else 0 : Nat) : Rat)
       /total (B.row z o).cells = B.kernel (z,o) y := by
  rw [← total_map (decode B.span) (B.row z o).cells]
  have h:=(B.deliveredRow z o).C1_T1_exact_law y
  simpa [deliveredRow,mapRow,total_map,select_map,kernel,Weighted.Row.kernel] using h

 theorem C1_T2_failure_partition (B : Selected Z O M I) (z : Z) (o : O) :
    (∑ z', ∑ f : BridgeFault, B.kernel (z,o) (z',.inl f))+
    (∑ z', ∑ i : I, B.kernel (z,o) (z',.inr i))=1 := by
  have h:=B.kernel.row_mass_one (z,o)
  simpa [LadderCompose.rowMass,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib] using h
end Selected
end C1.Mediation
