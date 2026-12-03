import C2.Interfaces
import C3.Boundary.Views

/-! Literal native-coordinate adapter. Only fault-free canonical states are
mapped to the generated safe input. Native-dynamics/global-kernel equivalence
remains the precisely stated inherited C2 obligation; recovery does not assume it.
No controller is granted this whole-auditor field map as an input. -/
namespace C3.Input.C2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open C3.Boundary.Views

def optCode {n:Nat} : Option (Fin n) → Nat
 | none=>0 | some i=>i.val+1

def bitCode (b:Bool) : Nat := if b then 1 else 0

def phaseCode : C2.Phase → Nat
 | .fund=>0 | .encode=>1 | .forward=>2 | .plant=>3 | .backward=>4 | .ack=>5 | .commit=>6

def usedCode : C2.Used → Nat
 | .empty=>0 | .noise=>1 | .plant=>2 | .noisePlant=>3 | .plantNoise=>4

def forwardCode : Option C2.ForwardSlot → Nat
 | none=>0
 | some b=>1+((((bitCode b.delivered*2+b.bit.val)*2+bitCode b.tag)*2+bitCode b.credit)*5+b.age.val)

def returnCode : Option C2.ReturnSlot → Nat
 | none=>0
 | some b=>1+(((bitCode b.returned*2+b.bit.val)*2+bitCode b.tag)*5+b.age.val)

def fields (s:C2.Live) (j : Fin 19) : Nat :=
 match j.val with
 | 0=>optCode s.controller | 1=>optCode s.plant | 2=>optCode s.forward | 3=>optCode s.backward
 | 4=>0 | 5=>optCode s.last | 6=>optCode s.requested | 7=>optCode s.pending
 | 8=>bitCode s.tag | 9=>phaseCode s.phase | 10=>bitCode s.gap
 | 11=>forwardCode s.outgoing | 12=>returnCode s.incoming | 13=>usedCode s.used
 | 14=>s.stocks.controller.val | 15=>s.stocks.forward.val
 | 16=>s.stocks.plant.val | 17=>s.stocks.backward.val
 | _=>if s.fault.isSome then 1 else 0

/-- Only no-fault states enter the selected input; other fault codes are not
claimed to be faithfully represented by the last bit above. -/
def InDomain (s:C2.Live) : Prop := s.fault=none

 theorem optCode_injective (n:Nat) : Function.Injective (@optCode n) := by
  intro a b h
  cases a <;> cases b <;> simp [optCode] at h ⊢
  exact Fin.ext h

 theorem bitCode_injective : Function.Injective bitCode := by decide
 theorem phaseCode_injective : Function.Injective phaseCode := by decide
 theorem usedCode_injective : Function.Injective usedCode := by decide
 theorem forwardCode_injective : Function.Injective forwardCode := by decide
 theorem returnCode_injective : Function.Injective returnCode := by decide

 theorem C3_T1_native_field_injective (s t:C2.Live)
    (hs:InDomain s) (ht:InDomain t) (h:fields s=fields t) : s=t := by
  have hc:=optCode_injective 8 (congrFun h 0)
  have hp:=optCode_injective 4 (congrFun h 1)
  have hf:=optCode_injective 1 (congrFun h 2)
  have hb:=optCode_injective 1 (congrFun h 3)
  have hl:=optCode_injective 2 (congrFun h 5)
  have hr:=optCode_injective 2 (congrFun h 6)
  have hn:=optCode_injective 2 (congrFun h 7)
  have htag:=bitCode_injective (congrFun h 8)
  have hph:=phaseCode_injective (congrFun h 9)
  have hg:=bitCode_injective (congrFun h 10)
  have ho:=forwardCode_injective (congrFun h 11)
  have hi:=returnCode_injective (congrFun h 12)
  have hu:=usedCode_injective (congrFun h 13)
  have hsc:C2.Stocks.controller s.stocks=C2.Stocks.controller t.stocks := Fin.ext (congrFun h 14)
  have hsf:C2.Stocks.forward s.stocks=C2.Stocks.forward t.stocks := Fin.ext (congrFun h 15)
  have hsp:C2.Stocks.plant s.stocks=C2.Stocks.plant t.stocks := Fin.ext (congrFun h 16)
  have hsb:C2.Stocks.backward s.stocks=C2.Stocks.backward t.stocks := Fin.ext (congrFun h 17)
  have hstock:s.stocks=t.stocks := by
    cases ss:s.stocks with
    | mk sc sf sp sb =>
      cases st:t.stocks with
      | mk tc tf tp tb =>
        simp only [ss, st] at hsc hsf hsp hsb
        subst tc
        subst tf
        subst tp
        subst tb
        rfl
  cases s
  cases t
  simp_all [InDomain]

 def whole (s:C2.Live) : Bundle := split (fields s)

 theorem C3_T1_native_view_readback (s:C2.Live) : rawDecode (whole s)=fields s :=
   C3_T1_view_roundtrip _

 theorem C3_T1_native_whole_injective :
    Function.Injective (fun s:{s:C2.Live // InDomain s}=>whole s.val) := by
   intro s t h
   apply Subtype.ext
   apply C3_T1_native_field_injective s.val t.val s.property t.property
   exact C3_T1_view_injective h

 theorem C3_T1_native_constituent_recovery (r:C2.Live→List Nat) :
    C3.Boundary.Recovers (fun s:{s:C2.Live // InDomain s}=>whole s.val) (fun s=>r s.val) :=
   C3.Boundary.C3_T1_injective_retains _ _ C3_T1_native_whole_injective
end C3.Input.C2
