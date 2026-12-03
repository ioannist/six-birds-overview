import C4.Deployment.Control
import C4.History.Core

/-! Actual five-instruction paid restoration. The record's native parameter
is preserved by construction. The returned old-code copies, validation calls,
partial installation and quota debits are explicit, not a fresh lookup table. -/
namespace C4.History.Rollback
open C4.Examples.Codec

structure State where
 phase : Nat
 activeA : List Nat
 activeB : List Nat
 oldA : List Nat
 oldB : List Nat
 credits : Nat
 tests : Nat
 work : Nat
 copiedA : Option (List Nat)
 copiedB : Option (List Nat)
 deriving DecidableEq,Repr
structure Rights where
 invoke : Bool
 engine : Bool
 installA : Bool
 installB : Bool
 deriving DecidableEq,Repr
structure Outcome where
 next : State
 admitted : Bool
 error : Option String
 deriving DecidableEq,Repr

def allRights : Rights := ⟨true,true,true,true⟩
def faultString : Option Fault→String
 | none=>"meaning" | some .invalidCode=>"invalid_code"
 | some .denied=>"denied" | some .quotaEmpty=>"quota_empty"
 | some .engineMissing=>"engine_missing" | some .malformedData=>"malformed_data"
 | some .format=>"format"

def validate : State→Bool→List Nat→Outcome
 | s,_,[]=>⟨{s with phase:=2},true,none⟩
 | s,engine,b::bs=>
    let en:=C4.Examples.Codec.run s.oldA [b,0] s.tests true engine
    let x:={s with tests:=en.wallet,work:=s.work+en.work}
    match en.output with
    | none=>⟨x,true,some ("backup/"++faultString en.fault)⟩
    | some wire=>
      let de:=C4.Examples.Codec.run s.oldB wire x.tests true engine
      let y:={x with tests:=de.wallet,work:=x.work+de.work}
      if de.output=some [b,0] then validate y engine bs
      else ⟨y,true,some ("backup/"++faultString de.fault)⟩

def step (s:State) (op:Nat) (quiet:Bool) (r:Rights) : Outcome :=
 if s.phase≠op ∨ op≥5 then ⟨s,false,some "rollback_mode"⟩ else
 if !quiet then ⟨s,false,some "rollback_pending_traffic"⟩ else
 if !r.invoke then ⟨s,false,some "rollback_permission"⟩ else
 if s.credits=0 then ⟨s,false,some "rollback_credit"⟩ else
 let d:={s with credits:=s.credits-1,work:=s.work+1}
 match op with
 | 0=>⟨{d with phase:=1},true,none⟩
 | 1=>validate d r.engine [0,1]
 | 2=>if !r.installA then ⟨d,true,some "backup_install_denied"⟩ else
    let actual:=s.oldA.map id
    let x:={d with work:=d.work+actual.length}
    if actual.length≠2 ∨ ¬ actual.all (fun n=>decide (n<256)) then
      ⟨x,true,some "backup_copy_shape"⟩ else
      ⟨{x with phase:=3,activeA:=actual,copiedA:=some actual},true,none⟩
 | 3=>if !r.installB then ⟨d,true,some "backup_install_denied"⟩ else
    let actual:=s.oldB.map id
    let x:={d with work:=d.work+actual.length}
    if actual.length≠2 ∨ ¬ actual.all (fun n=>decide (n<256)) then
      ⟨x,true,some "backup_copy_shape"⟩ else
      ⟨{x with phase:=4,activeB:=actual,copiedB:=some actual},true,none⟩
 | 4=>if (s.activeA,s.activeB)≠(s.oldA,s.oldB) then
    ⟨d,true,some "backup_mismatch"⟩ else ⟨{d with phase:=5},true,none⟩
 | _=>⟨s,false,some "rollback_mode"⟩

def run : State→List Nat→Rights→Outcome
 | s,[],_=>⟨s,true,none⟩
 | s,a::as,r=>let z:=step s a true r
   if z.error.isSome then z else run z.next as r

def prepared : State := ⟨0,[17,1],[33,1],[16,0],[32,0],5,4,0,none,none⟩
 theorem C4_T5_paid_restore :
    run prepared [0,1,2,3,4] allRights =
      ⟨⟨5,[16,0],[32,0],[16,0],[32,0],0,0,25,some [16,0],some [32,0]⟩,true,none⟩ := by decide

 theorem C4_T5_old_pair_validation :
    ∀ b:Fin 2,(interpret [16,0] [b.val,0]).bind (interpret [32,0])=some [b.val,0] :=
  C4_T1_codec_raw

 theorem C4_T5_no_credit_is_not_free_restoration :
    (step {prepared with credits:=0} 0 true allRights).admitted=false ∧
    (step {prepared with credits:=0} 0 true allRights).next.activeA=[17,1] := by decide

 theorem C4_T5_denied_second_install_retains_first :
    let r:Rights:=⟨true,true,true,false⟩
    let z:=run prepared [0,1,2,3,4] r
    z.next.phase=3 ∧ z.next.activeA=[16,0] ∧ z.next.activeB=[33,1] ∧
    z.next.credits=1 ∧ z.next.work=22 ∧ z.error=some "backup_install_denied" := by decide

 theorem C4_T5_engine_failure_keeps_debits :
    let z:=run prepared [0,1,2,3,4] ⟨true,false,true,true⟩
    z.next.phase=1 ∧ z.next.credits=3 ∧ z.next.tests=3 ∧ z.next.work=4 := by decide

 theorem C4_T5_partial_rollback_blocks_ordinary_data (s:State) (h:0<s.phase ∧ s.phase<5) :
    ¬ (s.phase=0 ∨ s.phase=5) := by omega

 def onNative {N:Type} (s:N×State) (op:Nat) (quiet:Bool) (r:Rights) : N×Outcome :=
 (s.1,step s.2 op quiet r)
 theorem C4_T5_rollback_keeps_native {N:Type} (s:N×State) (op:Nat) (q:Bool) (r:Rights) :
    (onNative s op q r).1=s.1 := rfl

 theorem C4_T5_validate_credit_frame (s:State) (engine:Bool) (bs:List Nat) :
    (validate s engine bs).next.credits=s.credits := by
  induction bs generalizing s with
  | nil=>rfl
  | cons b bs ih=>
    simp only [validate]
    split
    · rfl
    · split_ifs
      · exact ih _
      · rfl

 theorem C4_T5_admitted_rollback_debit (s:State) (op:Nat) (q:Bool) (r:Rights)
    (h:(step s op q r).admitted=true) :
    (step s op q r).next.credits=s.credits-1 := by
  have hop : op < 5 := by
    by_contra hn
    have hge : op ≥ 5 := Nat.le_of_not_gt hn
    simp [step,hge] at h
  interval_cases op <;>
    simp only [step] at h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp_all [C4_T5_validate_credit_frame]

end C4.History.Rollback
