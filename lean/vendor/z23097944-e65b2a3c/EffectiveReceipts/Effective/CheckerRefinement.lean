import EffectiveReceipts.Effective.WitnessChecker

/-! The compiled primitive checker refines the finite proof-list checker.
The numeral bound is intentionally conservative: listCode(rows)+1. The execution
can be accelerated on absorbing states, but no accelerator is needed by this proof. -/
namespace EffectiveReceipts.Effective
open OracleCode GeneratedEquations

structure CheckState where
  remaining : List Nat
  known : Finset Nat
  good : Bool
  deriving DecidableEq

def CheckState.encode (s : CheckState) : Nat :=
  pack3 (Encoding.listCode s.remaining) (Encoding.finiteSetCode s.known) (bit s.good)

def checkStateStep (m : Bool) (A : Oracle) (g b t : Nat) (s : CheckState) : CheckState :=
  match s.good,s.remaining with
  | false,_ => s
  | true,[] => s
  | true,l::ls => match checkLine m A g b t s.known l with
      | none => ⟨ls,s.known,false⟩
      | some S => ⟨ls,S,true⟩

def checkStateOutput (s : CheckState) : Option (Finset Nat) :=
  if s.good && s.remaining.isEmpty then some s.known else none

def checkerEnvironment (m : Bool) (g b r d : Nat) : Nat :=
  Nat.pair (if m then Nat.pair g r else Nat.pair (Nat.pair g b) r) d

def checkerStepProgram (m : Bool) : Prim :=
  if m then Generated.checkerStepMembership else Generated.checkerStepIndexed

def checkerProgram (m : Bool) : Prim :=
  if m then Generated.checkerMembership else Generated.checkerIndexed

/-! A named, compositional presentation of the generated checker step.  The
generated DAG remains the released syntax; this presentation prevents proofs
from flattening that DAG into one enormous simplifier expression. -/
private def pOne : Prim := .comp .succ .zero
private def pNonzero (p : Prim) : Prim := .comp Generated.nonzero p
private def pIszero (p : Prim) : Prim := .comp Generated.iszero p
private def pAdd (p q : Prim) : Prim := .comp Generated.add (.pair p q)
private def pSub (p q : Prim) : Prim := .comp Generated.sub (.pair p q)
private def pMul (p q : Prim) : Prim := .comp Generated.mul (.pair p q)
private def pEq (p q : Prim) : Prim := pIszero (pAdd (pSub p q) (pSub q p))
private def pAnd (p q : Prim) : Prim := pMul (pNonzero p) (pNonzero q)
private def pTuple3 (p q r : Prim) : Prim := .pair p (.pair q r)
private def pTuple4 (p q r t : Prim) : Prim := .pair p (.pair q (.pair r t))

private def stepCursor : Prim := .comp (.comp .left DSL.ident) .right
private def stepSeen : Prim := .comp (.comp .left (.comp .right DSL.ident)) .right
private def stepGood : Prim := .comp (.comp .right (.comp .right DSL.ident)) .right
private def stepRow : Prim := .comp Generated.head stepCursor
private def stepTag : Prim := .comp .left stepRow
private def stepRecord : Prim := .comp .left (.comp .right stepRow)
private def stepPremises : Prim := .comp .right (.comp .right stepRow)
private def stepFuel : Prim := .comp .left (.comp .right .left)
private def stepIndexedG : Prim := .comp .left (.comp .left (.comp .left .left))
private def stepIndexedB : Prim := .comp .right (.comp .left (.comp .left .left))
private def stepMembershipG : Prim := .comp .left (.comp .left .left)

private def stepSeedCondition : Prim :=
  pAnd (pEq stepTag .zero) (pEq stepPremises .zero)

private def stepRuleCondition : Prim :=
  pAnd (pEq stepTag pOne)
    (.comp Generated.maskSubset (.pair stepPremises stepSeen))

private def stepIndexedSeedTest : Prim :=
  pNonzero (.comp Generated.boundedObserver
    (pTuple4 .zero stepIndexedB stepRecord stepFuel))

private def stepMembershipSeedTest : Prim :=
  .comp .ask (.comp .succ (.comp Generated.double stepRecord))

private def stepIndexedRuleTest : Prim :=
  pNonzero (.comp Generated.boundedObserver
    (pTuple4 .zero stepIndexedG (.pair stepPremises stepRecord) stepFuel))

private def stepMembershipRuleTest : Prim :=
  pNonzero (.comp Generated.boundedObserver
    (pTuple4 (.pair pOne .zero) stepMembershipG
      (.pair stepPremises stepRecord) stepFuel))

private def stepRowOK (membership : Bool) : Prim :=
  DSL.choose stepSeedCondition
    (if membership then stepMembershipSeedTest else stepIndexedSeedTest)
    (DSL.choose stepRuleCondition
      (if membership then stepMembershipRuleTest else stepIndexedRuleTest) .zero)

private def finishCursor : Prim := .comp stepCursor .left
private def finishSeen : Prim := .comp stepSeen .left
private def finishGood : Prim := .comp stepGood .left
private def finishRecord : Prim := .comp stepRecord .left
private def finishTail : Prim := .comp Generated.tail finishCursor
private def finishNextSeen : Prim :=
  DSL.choose (pNonzero .right)
    (.comp Generated.setBit (.pair finishSeen finishRecord)) finishSeen
private def finishNextGood : Prim := pAnd finishGood .right
private def finishState : Prim :=
  pTuple3 finishTail finishNextSeen finishNextGood

private def checkerStepModel (membership : Bool) : Prim :=
  DSL.choose (pAnd stepGood (pNonzero stepCursor))
    (.comp finishState (.pair DSL.ident (stepRowOK membership))) .right

/-! The released checker is likewise exposed through a small compositional
model.  Its input is the encoded environment; after the loop, `checkerOut`
sees the pair of that environment and the encoded final state. -/
private def checkerInitial : Prim :=
  pTuple3 (.comp .right .right) .zero pOne

private def checkerBound : Prim :=
  .comp .succ (.comp .right .right)

private def checkerLoop (membership : Bool) : Prim :=
  DSL.iterate checkerInitial (checkerStepProgram membership) checkerBound

private def checkerTarget : Prim :=
  .comp .right (.comp .left .left)

private def checkerBitTest : Prim :=
  .comp Generated.bitAt (.pair stepSeen checkerTarget)

private def checkerOut : Prim :=
  pIszero (pAnd stepGood (pAnd (pIszero stepCursor) checkerBitTest))

private def checkerModel (membership : Bool) : Prim :=
  .comp checkerOut (.pair DSL.ident (checkerLoop membership))

@[simp] private theorem eval_zero_node (A : Oracle) (x : Nat) :
    Prim.eval A (.zero : Prim) x = 0 := rfl
@[simp] private theorem eval_succ_node (A : Oracle) (x : Nat) :
    Prim.eval A (.succ : Prim) x = x + 1 := rfl
@[simp] private theorem eval_left_node (A : Oracle) (x : Nat) :
    Prim.eval A (.left : Prim) x = (Nat.unpair x).1 := rfl
@[simp] private theorem eval_right_node (A : Oracle) (x : Nat) :
    Prim.eval A (.right : Prim) x = (Nat.unpair x).2 := rfl
@[simp] private theorem eval_pair_node (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (.pair p q) x = Nat.pair (Prim.eval A p x) (Prim.eval A q x) := rfl
@[simp] private theorem eval_comp_node (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (.comp p q) x = Prim.eval A p (Prim.eval A q x) := rfl

@[simp] private theorem eval_pOne (A : Oracle) (x : Nat) :
    Prim.eval A pOne x = 1 := by simp [pOne,Prim.eval]

@[simp] private theorem eval_pNonzero (A : Oracle) (p : Prim) (x : Nat) :
    Prim.eval A (pNonzero p) x = if Prim.eval A p x = 0 then 0 else 1 := by
  simp [pNonzero,Prim.eval]

@[simp] private theorem eval_pIszero (A : Oracle) (p : Prim) (x : Nat) :
    Prim.eval A (pIszero p) x = if Prim.eval A p x = 0 then 1 else 0 := by
  simp [pIszero,Prim.eval]

@[simp] private theorem eval_pAdd (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (pAdd p q) x = Prim.eval A p x + Prim.eval A q x := by
  simp [pAdd,Prim.eval]

@[simp] private theorem eval_pSub (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (pSub p q) x = Prim.eval A p x - Prim.eval A q x := by
  simp [pSub,Prim.eval]

@[simp] private theorem eval_pMul (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (pMul p q) x = Prim.eval A p x * Prim.eval A q x := by
  simp [pMul,Prim.eval]

@[simp] private theorem eval_pEq (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (pEq p q) x = if Prim.eval A p x = Prim.eval A q x then 1 else 0 := by
  simp [pEq]
  split_ifs <;> omega

@[simp] private theorem eval_pAnd (A : Oracle) (p q : Prim) (x : Nat) :
    Prim.eval A (pAnd p q) x =
      (if Prim.eval A p x = 0 then 0 else 1) *
        (if Prim.eval A q x = 0 then 0 else 1) := by
  simp [pAnd]

@[simp] private theorem eval_pTuple3 (A : Oracle) (p q r : Prim) (x : Nat) :
    Prim.eval A (pTuple3 p q r) x =
      Nat.pair (Prim.eval A p x) (Nat.pair (Prim.eval A q x) (Prim.eval A r x)) := by
  simp [pTuple3,Prim.eval]

@[simp] private theorem eval_pTuple4 (A : Oracle) (p q r t : Prim) (x : Nat) :
    Prim.eval A (pTuple4 p q r t) x = Nat.pair (Prim.eval A p x)
      (Nat.pair (Prim.eval A q x) (Nat.pair (Prim.eval A r x) (Prim.eval A t x))) := by
  simp [pTuple4,Prim.eval]

@[simp] private theorem eval_stepCursor_state (m : Bool) (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepCursor
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk xs S ok).encode) =
      Encoding.listCode xs := by
  simp [stepCursor,CheckState.encode,pack3,Prim.eval]

@[simp] private theorem eval_stepSeen_state (m : Bool) (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepSeen
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk xs S ok).encode) =
      Encoding.finiteSetCode S := by
  simp [stepSeen,CheckState.encode,pack3,Prim.eval]

@[simp] private theorem eval_stepGood_state (m : Bool) (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepGood
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk xs S ok).encode) = bit ok := by
  simp [stepGood,CheckState.encode,pack3,Prim.eval]

@[simp] private theorem eval_stepRow_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepRow
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S ok).encode) = l := by
  simp [stepRow,Prim.eval,Encoding.listCode]

@[simp] private theorem eval_stepTag_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepTag
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S ok).encode) =
      tagOf l := by
  simp [stepTag,tagOf,Prim.eval]

@[simp] private theorem eval_stepRecord_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepRecord
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S ok).encode) =
      conclusionOf l := by
  simp [stepRecord,conclusionOf,Prim.eval]

@[simp] private theorem eval_stepPremises_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepPremises
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S ok).encode) =
      maskOf l := by
  simp [stepPremises,maskOf,Prim.eval]

@[simp] private theorem eval_stepFuel_state (m : Bool) (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepFuel
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk xs S ok).encode) =
      (Nat.unpair d).1 := by
  cases m <;> simp [stepFuel,checkerEnvironment,Prim.eval]

@[simp] private theorem eval_stepIndexedG_state (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepIndexedG
      (Nat.pair (checkerEnvironment false g b r d) (CheckState.mk xs S ok).encode) = g := by
  simp [stepIndexedG,checkerEnvironment,Prim.eval]

@[simp] private theorem eval_stepIndexedB_state (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepIndexedB
      (Nat.pair (checkerEnvironment false g b r d) (CheckState.mk xs S ok).encode) = b := by
  simp [stepIndexedB,checkerEnvironment,Prim.eval]

@[simp] private theorem eval_stepMembershipG_state (A : Oracle)
    (g b r d : Nat) (xs : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepMembershipG
      (Nat.pair (checkerEnvironment true g b r d) (CheckState.mk xs S ok).encode) = g := by
  simp [stepMembershipG,checkerEnvironment,Prim.eval]

private theorem checkerStepProgram_eq_model (m : Bool) :
    checkerStepProgram m = checkerStepModel m := by
  cases m <;> rfl

private theorem checkerProgram_eq_model (m : Bool) :
    checkerProgram m = checkerModel m := by
  cases m <;> rfl

private theorem observed_isSome (o : Option Nat) :
    (if (match o with | none=>0 | some y=>y+1)=0 then 0 else 1)=bit o.isSome := by
  cases o <;> simp [bit]

@[simp] theorem setBit_code (S : Finset Nat) (r : Nat) :
    setBitValue (Encoding.finiteSetCode S) r = Encoding.finiteSetCode (insert r S) := by
  have h := congrArg Encoding.finiteSetCode (setBit_decode (Encoding.finiteSetCode S) r)
  simpa [Encoding.finiteSetCode_maskDecode,Encoding.maskDecode_finiteSetCode] using h

private theorem eval_stepSeedCondition_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepSeedCondition
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S ok).encode) =
      if tagOf l = 0 ∧ maskOf l = 0 then 1 else 0 := by
  simp [stepSeedCondition,Prim.eval]
  split_ifs <;> simp_all

private theorem eval_stepRuleCondition_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepRuleCondition
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S ok).encode) =
      if tagOf l = 1 ∧ Encoding.maskDecode (maskOf l) ⊆ S then 1 else 0 := by
  simp [stepRuleCondition,Prim.eval,Encoding.maskDecode_finiteSetCode]
  split_ifs <;> simp_all

private theorem eval_stepIndexedSeedTest_state (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepIndexedSeedTest
      (Nat.pair (checkerEnvironment false g b r d) (CheckState.mk (l::ls) S ok).encode) =
      bit (succeeds A b (conclusionOf l) (Nat.unpair d).1) := by
  simpa [stepIndexedSeedTest,Prim.eval,succeeds] using
    observed_isSome (evalBounded A b (conclusionOf l) (Nat.unpair d).1)

private theorem eval_stepMembershipSeedTest_state (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepMembershipSeedTest
      (Nat.pair (checkerEnvironment true g b r d) (CheckState.mk (l::ls) S ok).encode) =
      bit (A (2 * conclusionOf l + 1)) := by
  simp [stepMembershipSeedTest,Prim.eval,Nat.mul_comm]

private theorem eval_stepIndexedRuleTest_state (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepIndexedRuleTest
      (Nat.pair (checkerEnvironment false g b r d) (CheckState.mk (l::ls) S ok).encode) =
      bit (succeeds A g (Nat.pair (maskOf l) (conclusionOf l)) (Nat.unpair d).1) := by
  simpa [stepIndexedRuleTest,Prim.eval,succeeds] using
    observed_isSome
      (evalBounded A g (Nat.pair (maskOf l) (conclusionOf l)) (Nat.unpair d).1)

private theorem eval_stepMembershipRuleTest_state (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) (ok : Bool) :
    Prim.eval A stepMembershipRuleTest
      (Nat.pair (checkerEnvironment true g b r d) (CheckState.mk (l::ls) S ok).encode) =
      bit (succeeds (adaptOracle A (Nat.pair 1 0)) g
        (Nat.pair (maskOf l) (conclusionOf l)) (Nat.unpair d).1) := by
  simpa [stepMembershipRuleTest,Prim.eval,succeeds] using
    observed_isSome (evalBounded (adaptOracle A (Nat.pair 1 0)) g
      (Nat.pair (maskOf l) (conclusionOf l)) (Nat.unpair d).1)

private theorem eval_stepRowOK_state (m : Bool) (A : Oracle)
    (g b r d l : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A (stepRowOK m)
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) =
      bit (checkLine m A g b (Nat.unpair d).1 S l).isSome := by
  cases m <;>
    simp only [stepRowOK,if_false,if_true,eval_choose,
      eval_stepSeedCondition_state,eval_stepRuleCondition_state,
      eval_stepIndexedSeedTest_state,eval_stepMembershipSeedTest_state,
      eval_stepIndexedRuleTest_state,eval_stepMembershipRuleTest_state]
  all_goals
    simp [checkLine,seedTest,baseOracle]
    split_ifs <;> simp_all [Prim.eval,eval_stepIndexedSeedTest_state,
      eval_stepMembershipSeedTest_state,eval_stepIndexedRuleTest_state,
      eval_stepMembershipRuleTest_state,bit]

private theorem eval_finishTail_state (m : Bool) (A : Oracle)
    (g b r d l z : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A finishTail (Nat.pair
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) z) =
      Encoding.listCode ls := by
  simp [finishTail,finishCursor,Prim.eval,Encoding.listCode]

private theorem eval_finishSeen_state (m : Bool) (A : Oracle)
    (g b r d l z : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A finishSeen (Nat.pair
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) z) =
      Encoding.finiteSetCode S := by
  simp [finishSeen,Prim.eval]

private theorem eval_finishRecord_state (m : Bool) (A : Oracle)
    (g b r d l z : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A finishRecord (Nat.pair
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) z) =
      conclusionOf l := by
  simp [finishRecord,Prim.eval]

private theorem eval_finishNextSeen_state (m : Bool) (A : Oracle)
    (g b r d l z : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A finishNextSeen (Nat.pair
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) z) =
      if z = 0 then Encoding.finiteSetCode S
        else Encoding.finiteSetCode (insert (conclusionOf l) S) := by
  rw [finishNextSeen,eval_choose,eval_pNonzero,eval_right_node,Nat.unpair_pair]
  by_cases hz : z = 0
  · subst z
    simp only [if_pos]
    exact eval_finishSeen_state m A g b r d l 0 ls S
  · simp only [hz,if_false]
    rw [eval_comp_node,eval_pair_node,eval_finishSeen_state,
      eval_finishRecord_state,eval_setBit,setBit_code]
    simp

private theorem eval_finishNextGood_state (m : Bool) (A : Oracle)
    (g b r d l z : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A finishNextGood (Nat.pair
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) z) =
      if z = 0 then 0 else 1 := by
  simp [finishNextGood,finishGood,eval_comp_node,eval_right_node,Nat.unpair_pair,bit]

private theorem eval_finishState_state (m : Bool) (A : Oracle)
    (g b r d l z : Nat) (ls : List Nat) (S : Finset Nat) :
    Prim.eval A finishState (Nat.pair
      (Nat.pair (checkerEnvironment m g b r d) (CheckState.mk (l::ls) S true).encode) z) =
      pack3 (Encoding.listCode ls)
        (if z = 0 then Encoding.finiteSetCode S
          else Encoding.finiteSetCode (insert (conclusionOf l) S))
        (if z = 0 then 0 else 1) := by
  simp only [finishState,eval_pTuple3,eval_finishTail_state,
    eval_finishNextSeen_state,eval_finishNextGood_state,pack3]

set_option maxRecDepth 10000 in
/-- Every active line is evaluated once. Rejected and exhausted states absorb. -/
theorem compiled_checker_step (m : Bool) (A : Oracle) (g b r d : Nat) (s : CheckState) :
    Prim.eval A (checkerStepProgram m) (Nat.pair (checkerEnvironment m g b r d) s.encode)=
      (checkStateStep m A g b (Nat.unpair d).1 s).encode := by
  rcases s with ⟨ls,S,ok⟩
  rw [checkerStepProgram_eq_model]
  cases ok with
  | false =>
      cases m <;>
        simp [checkerStepModel,pAnd,pNonzero,pMul,stepGood,CheckState.encode,
          checkStateStep,Prim.eval,eval_choose,eval_ident,eval_nonzero,eval_mul,pack3,bit]
  | true =>
      cases ls with
      | nil =>
          cases m <;>
            simp [checkerStepModel,pAnd,pNonzero,pMul,stepGood,stepCursor,
              CheckState.encode,checkStateStep,Prim.eval,eval_choose,eval_ident,
              eval_nonzero,eval_mul,pack3,bit,Encoding.listCode]
      | cons l ls =>
          have hz := eval_stepRowOK_state m A g b r d l ls S
          have hactive : Prim.eval A (pAnd stepGood (pNonzero stepCursor))
              (Nat.pair (checkerEnvironment m g b r d)
                (CheckState.mk (l::ls) S true).encode) = 1 := by
            simp [Encoding.listCode,bit]
          cases hc : checkLine m A g b (Nat.unpair d).1 S l with
          | none =>
              have hz0 : Prim.eval A (stepRowOK m)
                  (Nat.pair (checkerEnvironment m g b r d)
                    (CheckState.mk (l::ls) S true).encode) = 0 := by
                simpa [hc,bit] using hz
              rw [checkerStepModel,eval_choose,hactive]
              simp only [if_false,Prim.eval,eval_ident,Nat.unpair_pair,hz0,
                eval_finishState_state]
              simp [checkStateStep,hc,CheckState.encode,pack3,bit]
          | some T =>
              have hT : T = insert (conclusionOf l) S := (checkLine_sound hc).1
              subst T
              have hz1 : Prim.eval A (stepRowOK m)
                  (Nat.pair (checkerEnvironment m g b r d)
                    (CheckState.mk (l::ls) S true).encode) = 1 := by
                simpa [hc,bit] using hz
              rw [checkerStepModel,eval_choose,hactive]
              simp only [if_false,Prim.eval,eval_ident,Nat.unpair_pair,hz1,
                eval_finishState_state]
              simp [checkStateStep,hc,CheckState.encode,pack3,bit]

/-- Elementary iteration identity, exported for all code-state simulations. -/
theorem iterate_step_first {α : Type} (f : α→α) (s : α) (n : Nat) :
    Nat.rec (motive := fun _ => α) s (fun _ v=>f v) (n+1)=
      Nat.rec (motive := fun _ => α) (f s) (fun _ v=>f v) n := by
  induction n <;> simp_all

theorem check_bad_absorbs (m : Bool) (A : Oracle) (g b t : Nat)
    (ls : List Nat) (S : Finset Nat) (n : Nat) :
    Nat.rec (motive := fun _ => CheckState) (CheckState.mk ls S false)
      (fun _ st=>checkStateStep m A g b t st) n=CheckState.mk ls S false := by
  induction n <;> simp_all [checkStateStep]

theorem check_empty_absorbs (m : Bool) (A : Oracle) (g b t : Nat)
    (S : Finset Nat) (n : Nat) :
    Nat.rec (motive := fun _ => CheckState) (CheckState.mk [] S true)
      (fun _ st=>checkStateStep m A g b t st) n=CheckState.mk [] S true := by
  induction n <;> simp_all [checkStateStep]

/-- Enough iterations cover every listed line; after termination all states are
absorbing. The claim does not give any whole-closure decision bound. -/
theorem finite_loop_checks_lines (m : Bool) (A : Oracle) (g b t : Nat)
    (ls : List Nat) (S : Finset Nat)
    (n : Nat) (hn : ls.length≤n) :
    checkStateOutput (Nat.rec (motive := fun _ => CheckState) (CheckState.mk ls S true)
      (fun _ st=>checkStateStep m A g b t st) n)=runLines m A g b t S ls := by
  induction ls generalizing S n with
  | nil => simp [check_empty_absorbs,checkStateOutput,runLines]
  | cons l ls ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
          rw [iterate_step_first]
          cases hc : checkLine m A g b t S l with
          | none =>
              rw [show checkStateStep m A g b t (CheckState.mk (l :: ls) S true) =
                  CheckState.mk ls S false by simp [checkStateStep, hc]]
              rw [check_bad_absorbs]
              simp [checkStateOutput, runLines, hc]
          | some T =>
              simpa [checkStateStep,hc,runLines] using ih T n (by simpa using hn)

theorem numeric_checker_iteration (m : Bool) (A : Oracle) (g b r d : Nat)
    (s : CheckState) (n : Nat) :
    Nat.rec (motive := fun _ => Nat) s.encode
      (fun _ st=>Prim.eval A (checkerStepProgram m)
        (Nat.pair (checkerEnvironment m g b r d) st)) n =
      (Nat.rec (motive := fun _ => CheckState) s
        (fun _ st=>checkStateStep m A g b (Nat.unpair d).1 st) n).encode := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.rec,ih,compiled_checker_step]

private theorem eval_checkerInitial (m : Bool) (A : Oracle) (g b r d : Nat) :
    Prim.eval A checkerInitial (checkerEnvironment m g b r d) =
      pack3 (Nat.unpair d).2 0 1 := by
  cases m <;>
    simp [checkerInitial, checkerEnvironment, pack3, Prim.eval]

private theorem eval_checkerBound (m : Bool) (A : Oracle) (g b r d : Nat) :
    Prim.eval A checkerBound (checkerEnvironment m g b r d) =
      (Nat.unpair d).2 + 1 := by
  cases m <;>
    simp [checkerBound, checkerEnvironment, Prim.eval]

private theorem eval_checkerLoop (m : Bool) (A : Oracle) (g b r d : Nat) :
    Prim.eval A (checkerLoop m) (checkerEnvironment m g b r d) =
      Nat.rec (pack3 (Nat.unpair d).2 0 1)
        (fun _ st => Prim.eval A (checkerStepProgram m)
          (Nat.pair (checkerEnvironment m g b r d) st))
        ((Nat.unpair d).2 + 1) := by
  rw [checkerLoop, eval_iterate, eval_checkerInitial, eval_checkerBound]

private theorem eval_checkerTarget_state (m : Bool) (A : Oracle) (g b r d : Nat)
    (s : CheckState) :
    Prim.eval A checkerTarget
      (Nat.pair (checkerEnvironment m g b r d) s.encode) = r := by
  cases m <;> simp [checkerTarget, checkerEnvironment, Prim.eval]

private theorem eval_checkerBitTest_state (m : Bool) (A : Oracle) (g b r d : Nat)
    (s : CheckState) :
    Prim.eval A checkerBitTest
      (Nat.pair (checkerEnvironment m g b r d) s.encode) =
        Encoding.finiteSetCode s.known / 2 ^ r % 2 := by
  rcases s with ⟨xs, S, ok⟩
  rw [checkerBitTest, eval_comp_node, eval_pair_node,
    eval_stepSeen_state, eval_checkerTarget_state, eval_bitAt]

private theorem eval_checkerOut_state (m : Bool) (A : Oracle) (g b r d : Nat)
    (s : CheckState) :
    Prim.eval A checkerOut
        (Nat.pair (checkerEnvironment m g b r d) s.encode) =
      if bit s.good = 0 ∨ Encoding.listCode s.remaining ≠ 0 ∨
          Encoding.finiteSetCode s.known / 2 ^ r % 2 = 0 then 1 else 0 := by
  rcases s with ⟨xs, S, ok⟩
  have hm := Nat.mod_lt (Encoding.finiteSetCode S / 2 ^ r) (by decide : 0 < 2)
  simp only [checkerOut, eval_pIszero, eval_pAnd, eval_stepGood_state,
    eval_stepCursor_state, eval_checkerBitTest_state]
  split_ifs <;> omega

private theorem checker_output_formula (r : Nat) (s : CheckState) :
    (if bit s.good=0 ∨ Encoding.listCode s.remaining≠0 ∨
        (Encoding.finiteSetCode s.known)/2^r%2=0 then 1 else 0)=
      (match checkStateOutput s with
       | none=>1
       | some S=>if r∈S then 0 else 1) := by
  have hm := Nat.mod_lt ((Encoding.finiteSetCode s.known)/2^r) (by decide : 0<2)
  have hmem := Encoding.mem_maskDecode (Encoding.finiteSetCode s.known) r
  simp only [Encoding.maskDecode_finiteSetCode,Encoding.maskMember,decide_eq_true_eq] at hmem
  rcases s with ⟨ls,S,ok⟩
  cases ok <;> cases ls <;>
    simp [checkStateOutput,bit,Encoding.listCode] <;>
    split_ifs <;> simp_all <;> omega

/-- Literal generated checker syntax agrees with the native finite-list checker. -/
theorem compiled_checker_correct (m : Bool) (A : Oracle) (g b d r : Nat) :
    Prim.eval A (checkerProgram m) (checkerEnvironment m g b r d)=
      if checkCertificate m A g b d r then 0 else 1 := by
  let ls := Encoding.listDecode (Nat.unpair d).2
  let n := (Nat.unpair d).2+1
  have hlen : ls.length≤n := by
    have := Encoding.list_length_le_code ls
    simpa [ls,n,Encoding.listCode_listDecode] using Nat.le_succ_of_le this
  have hrun := finite_loop_checks_lines m A g b (Nat.unpair d).1 ls ∅ n hlen
  have henc := numeric_checker_iteration m A g b r d ⟨ls,∅,true⟩ n
  have initial : (CheckState.mk ls ∅ true).encode=pack3 (Nat.unpair d).2 0 1 := by
    simp [CheckState.encode,ls,Encoding.listCode_listDecode,Encoding.finiteSetCode,bit,pack3]
  rw [checkerProgram_eq_model, checkerModel, eval_comp_node, eval_pair_node,
    eval_ident, eval_checkerLoop, ← initial, henc, eval_checkerOut_state]
  have hout := checker_output_formula r
    (Nat.rec (CheckState.mk ls ∅ true)
      (fun _ st=>checkStateStep m A g b (Nat.unpair d).1 st) n)
  rw [hrun] at hout
  cases hr : runLines m A g b (Nat.unpair d).1 ∅ ls with
  | none => simpa [checkCertificate, ls, n, hr] using hout
  | some T => simpa [checkCertificate, ls, n, hr] using hout

@[simp] theorem compiled_indexed_checker (A : Oracle) (g b d r : Nat) :
    Prim.eval A Generated.checkerIndexed (Nat.pair (Nat.pair (Nat.pair g b) r) d)=
      if checkCertificate false A g b d r then 0 else 1 :=
  compiled_checker_correct false A g b d r

@[simp] theorem compiled_membership_checker (A : Oracle) (g d r : Nat) :
    Prim.eval A Generated.checkerMembership (Nat.pair (Nat.pair g r) d)=
      if checkCertificate true A g 0 d r then 0 else 1 :=
  compiled_checker_correct true A g 0 d r

end EffectiveReceipts.Effective
