import C1.Ported
import B2.Representation.Vector

namespace C1
open scoped BigOperators
open B2.Stored
open Weighted

abbrev Value (n o : Nat) := Outcome (Fin n) (Fin o)

structure Table (n i o : Nat) where
  rows : V (Weighted.Row (Value n o)) (n*i)

 def address {n i : Nat} (x : Fin n) (u : Fin i) : Fin (n*i) :=
  ⟨x.val*i+u.val,by
    have h := Nat.mul_le_mul_right i (Nat.succ_le_of_lt x.isLt)
    have hu := u.isLt
    simp only [Nat.succ_mul] at h
    omega⟩

 def Table.row {n i o} (T : Table n i o) (x : Fin n) (u : Fin i) :=
  T.rows.get (address x u)

 def Table.kernel {n i o} (T : Table n i o) :
    LadderCompose.StochasticKernel (Fin n × Fin i) (Value n o) :=
  Weighted.Row.kernel (fun p => T.row p.1 p.2)

def Table.tabulate {n i o} (f : Fin n → Fin i → Weighted.Row (Value n o)) : Table n i o where
  rows := V.tabulate (n*i) (fun k =>
    dite (0 < i)
      (fun hi => f ⟨k.val/i,by exact (Nat.div_lt_iff_lt_mul hi).mpr k.isLt⟩
        ⟨k.val%i,Nat.mod_lt _ hi⟩)
      (fun hi => False.elim (by
        have h := k.isLt
        simp [Nat.eq_zero_of_not_pos hi] at h)))

 theorem row_tabulate {n i o} (f : Fin n → Fin i → Weighted.Row (Value n o))
    (x : Fin n) (u : Fin i) : (Table.tabulate f).row x u = f x u := by
  have hi : 0 < i := Nat.zero_lt_of_lt u.isLt
  simp only [Table.row,Table.tabulate,V.get_tabulate,dite_true,hi,address]
  congr 1
  · apply Fin.ext
    change (x.val * i + u.val) / i = x.val
    rw [Nat.mul_comm x.val i, Nat.mul_add_div hi]
    simp [Nat.div_eq_of_lt u.isLt]
  · apply Fin.ext
    simp [Nat.add_mod,Nat.mod_eq_of_lt u.isLt]

/-- Metered interval selection, operating on compressed cells. -/
def selectProbe {α : Type} : Weighted.Cells α → Nat → Option α × Nat
  | [], _ => (none,0)
  | (a,n)::xs,t => if t<n then (some a,1) else
      let r:=selectProbe xs (t-n)
      (r.1,r.2+1)

 theorem selectProbe_value {α : Type} (xs : Weighted.Cells α) (t : Nat) :
    (selectProbe xs t).1 = Weighted.select xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,n⟩
    by_cases h : t<n <;> simp [selectProbe,Weighted.select,h,ih]

 theorem selectProbe_bound {α : Type} (xs : Weighted.Cells α) (t : Nat) :
    (selectProbe xs t).2 ≤ xs.length := by
  induction xs generalizing t with
  | nil => simp [selectProbe]
  | cons p xs ih =>
    rcases p with ⟨a,n⟩
    simp only [selectProbe]
    split
    · simp
    · have h:=ih (t-n); simp only [List.length_cons]; omega

 def Table.eval {n i o} (T : Table n i o) (x : Fin n) (u : Fin i) (ticket : Nat) :
    Option (Value n o) × Nat :=
  let row:=T.rows.probe (address x u)
  let result:=selectProbe row.1.cells ticket
  (result.1,row.2+result.2)

 theorem C1_T1_table_value {n i o} (T : Table n i o) (x : Fin n) (u : Fin i) (t : Nat) :
    (T.eval x u t).1 = Weighted.select (T.row x u).cells t := by
  simp [Table.eval,Table.row,selectProbe_value]

 theorem C1_T1_table_histogram {n i o} (T : Table n i o) (x : Fin n) (u : Fin i)
    (y : Value n o) :
    ((∑ t : Fin (Weighted.total (T.row x u).cells),
        if (T.eval x u t).1 = some y then 1 else 0 : Nat) : Rat) /
      Weighted.total (T.row x u).cells = T.kernel (x,u) y := by
  simp only [C1_T1_table_value]
  exact Weighted.Row.C1_T1_exact_law (T.row x u) y

 theorem table_sample_in_support {n i o} (T : Table n i o) (x : Fin n) (u : Fin i)
    (t : Nat) (y : Value n o) (h : (T.eval x u t).1=some y) :
    0<T.kernel (x,u) y := by
  rw [C1_T1_table_value] at h
  have hw:=Weighted.selected_weight_positive _ t y h
  have hd:0<(Weighted.total (T.row x u).cells : Rat) := by exact_mod_cast (T.row x u).positive
  change 0<(Weighted.weight y (T.row x u).cells : Rat)/(Weighted.total (T.row x u).cells : Rat)
  apply div_pos
  · exact_mod_cast hw
  · exact hd

 theorem C1_T1_table_work {n i o} (T : Table n i o) (x : Fin n) (u : Fin i) (t : Nat) :
    (T.eval x u t).2 ≤ x.val*i+u.val+1+(T.row x u).cells.length := by
  have h:=selectProbe_bound (T.row x u).cells t
  simpa [Table.eval,Table.row,address] using Nat.add_le_add_left h (x.val*i+u.val+1)

end C1
