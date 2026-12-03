import C2.Resources.Balance

/-! Literal transfer-occurrence identities and signed local postings.
A cursor supplied at a cut is not authentication of its pre-cut origin. -/
namespace C2.Resources
open scoped BigOperators

inductive Account where
  | controller | forward | plant | backward | buffer | returnBuffer
  deriving DecidableEq, Fintype, Repr

structure Transfer where
  source : Account
  target : Account
  amount : Nat
  occurrence : Nat
  deriving DecidableEq, Repr

def incidence (t : Transfer) (a : Account) : Int :=
  (if a=t.target then (t.amount:Int) else 0) - (if a=t.source then (t.amount:Int) else 0)

theorem C2_T4_internal_cancel (t : Transfer) : (∑ a,incidence t a)=0 := by
  simp [incidence,Finset.sum_sub_distrib]

structure LocalAccount where
  before : Account → Int
  after : Account → Int
  supplied : Account → Int
  consumed : Account → Int
  transfers : List Transfer

def LocalBalance (r : LocalAccount) : Prop := ∀ a,
  r.after a=r.before a+r.supplied a-r.consumed a+(r.transfers.map (fun t=>incidence t a)).sum

theorem transfer_list_cancel (xs : List Transfer) :
    (∑ a,(xs.map (fun t=>incidence t a)).sum)=0 := by
  induction xs with
  | nil=>simp
  | cons t ts ih=>simp [Finset.sum_add_distrib,C2_T4_internal_cancel,ih]

theorem C2_T4_local_sum (r : LocalAccount) (h:LocalBalance r) :
    (∑ a,r.after a)+(∑ a,r.consumed a)=(∑ a,r.before a)+(∑ a,r.supplied a) := by
  have he:(∑ a,r.after a)=∑ a,(r.before a+r.supplied a-r.consumed a+(r.transfers.map (fun t=>incidence t a)).sum) :=
    Finset.sum_congr rfl (fun a _=>h a)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,transfer_list_cancel] at he
  omega

inductive TransferAction where | idle | send | receive
  deriving DecidableEq, Repr
structure TransferCursor where
  next : Nat
  pending : Option Nat
  deriving DecidableEq, Repr
structure TransferRecord where
  occurrence : Nat
  origin : Nat
  receipt : Bool
  deriving DecidableEq, Repr

def transferStep (c : TransferCursor) : TransferAction → Option (TransferCursor × List TransferRecord)
 | .idle=>some (⟨c.next+1,c.pending⟩,[])
 | .send=>match c.pending with
   | some _=>none
   | none=>some (⟨c.next+1,some c.next⟩,[⟨c.next,c.next,false⟩])
 | .receive=>match c.pending with
   | none=>none
   | some b=>some (⟨c.next+1,none⟩,[⟨c.next,b,true⟩])

def transferScan : TransferCursor → List TransferAction → Option (TransferCursor × List TransferRecord)
 | c,[]=>some (c,[])
 | c,a::as=>do
   let (d,head)←transferStep c a
   let (f,tail)←transferScan d as
   pure (f,head++tail)

theorem C2_T4_receive_actual_origin (c : TransferCursor) (b : Nat) (h:c.pending=some b) :
    transferStep c .receive=some (⟨c.next+1,none⟩,[⟨c.next,b,true⟩]) := by simp [transferStep,h]

theorem no_receive_without_origin (c : TransferCursor) (h:c.pending=none) :
    transferStep c .receive=none := by simp [transferStep,h]

theorem no_double_send (c : TransferCursor) (b : Nat) (h:c.pending=some b) :
    transferStep c .send=none := by simp [transferStep,h]

theorem C2_T4_transfer_scan_append (c : TransferCursor) (a b : List TransferAction) :
    transferScan c (a++b)=(do
      let (d,head)←transferScan c a
      let (f,tail)←transferScan d b
      pure (f,head++tail)) := by
  induction a generalizing c with
  | nil=>simp [transferScan]
  | cons x xs ih=>
    simp only [List.cons_append,transferScan]
    cases h:transferStep c x with
    | none=>simp [h]
    | some p=>
      rcases p with ⟨d,es⟩
      cases hh : transferScan d xs with
      | none => simp [h, ih, hh]
      | some p =>
        rcases p with ⟨e, mid⟩
        cases ht : transferScan e b with
        | none => simp [h, ih, hh, ht]
        | some p =>
          rcases p with ⟨f, tail⟩
          simp [h, ih, hh, ht, List.append_assoc]

theorem C2_T4_literal_transfer_example :
    transferScan ⟨0,none⟩ [.send,.idle,.receive,.send,.receive]=
      some (⟨5,none⟩,[⟨0,0,false⟩,⟨2,0,true⟩,⟨3,3,false⟩,⟨4,3,true⟩]) := by decide

end C2.Resources
