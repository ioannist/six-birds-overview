import EffectiveReceipts.Effective.Decision
import EffectiveReceipts.Diagonal

/-! Relative diagonalization in the actual frozen Code semantics. All codes
below are constructed from the original constructors. No oracle-dependent
choice of a self-index, enumeration of total-only programs, or halting axiom is
used. Classical decisions in oracle VALUES are not algorithms in the base. -/
namespace EffectiveReceipts.Effective.Jump
open OracleCode EffectiveReceipts.Effective.Decision

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- D(n) asks the hypothetical decider whether program n halts at input n,
then halts exactly on the claimed negative answer. -/
def diagonalCode (d : Code) : Code :=
  Landing.choose (.comp d (.pair ident ident)) .zero nowhere

theorem diagonal_equation {A : Oracle} {d : Code}
    (hd : sem A d=characteristic (setOracle (Halting A))) (n : Nat) :
    sem A (diagonalCode d) n=
      if Nat.pair n n∈Halting A then Part.none else Part.some 0 := by
  classical
  have ht : sem A (.comp d (.pair ident ident)) n=
      Part.some (bit (setOracle (Halting A) (Nat.pair n n))) := by
    simp [sem,sem_ident,hd,characteristic]
  rw [diagonalCode,choose_bit ht]
  by_cases hh : Nat.pair n n∈Halting A <;>
    simp [setOracle,hh,sem,sem_nowhere]

theorem strict (A : Oracle) : ¬Decides A (Halting A) := by
  classical
  rintro ⟨d,hd⟩
  let p := diagonalCode d
  let n := p.encode
  have self : Nat.pair n n∈Halting A ↔ (sem A p n).Dom := by
    simp [Halting,domain_iff_sem_dom,n,codeOfIndex_encode]
  have eqn := diagonal_equation hd n
  change sem A p n=(if Nat.pair n n∈Halting A then Part.none else Part.some 0) at eqn
  by_cases hh : Nat.pair n n∈Halting A
  · have dom := self.mp hh
    rw [eqn,if_pos hh] at dom
    exact dom
  · have dom : (sem A p n).Dom := by rw [eqn,if_neg hh]; trivial
    exact hh (self.mpr dom)

theorem halting_ce (A : Oracle) : CE A (Halting A) :=
  ⟨searchCode.encode,halting_domain A⟩

@[simp] theorem jumpOracle_eq_setOracle (A : Oracle) :
    jumpOracle A=setOracle (Halting A) := by
  classical
  funext n
  simp [jumpOracle,setOracle]

theorem jump_not_below (A : Oracle) : ¬Below (jumpOracle A) A := by
  simpa [Below,Decides] using strict A

theorem complement_not_ce (A : Oracle) : ¬CE A (Halting A)ᶜ := by
  intro h
  exact strict A (complementary_ce_decidable (halting_ce A) h)

/-- Query A at x; halt with value zero only when A(x)=true. -/
def positiveAsk : Code := Landing.choose .ask nowhere .zero

theorem positiveAsk_sem (A : Oracle) (x : Nat) :
    sem A positiveAsk x=if A x then Part.some 0 else Part.none := by
  rw [positiveAsk,choose_bit (show sem A .ask x=Part.some (bit (A x)) from rfl)]
  cases h : A x <;> simp [h,sem,sem_nowhere]

def baseQuery : Code := .comp .ask (.pair (quote positiveAsk.encode) ident)

theorem baseQuery_correct (A : Oracle) :
    sem (jumpOracle A) baseQuery=characteristic A := by
  classical
  funext x
  have mem : Nat.pair positiveAsk.encode x∈Halting A ↔ A x=true := by
    cases h : A x <;>
      simp [Halting,domain_iff_sem_dom,codeOfIndex_encode,positiveAsk_sem,h]
  simp only [baseQuery,sem,sem_quote,sem_ident,Part.bind_some,Part.map_some]
  simp [characteristic,jumpOracle,mem,bit]

theorem base_below_jump (A : Oracle) : Below A (jumpOracle A) :=
  ⟨baseQuery,baseQuery_correct A⟩

def DecidesEveryCE (A C : Oracle) : Prop := ∀e,Decides C (domain A e)

theorem jump_decides_every_ce (A : Oracle) : DecidesEveryCE A (jumpOracle A) := by
  intro e
  refine ⟨jumpMembershipCode e,?_⟩
  funext x
  rw [jump_membership_decides]
  classical
  simp [characteristic,setOracle,bit,Halting]

/-- The lower bound does not require a uniform choice of all deciders. Selecting
the single universal halting domain suffices. The base-extension premise is
recorded by the wrapper below but is mathematically unnecessary for this step. -/
theorem complete_decision_lower_core {A C : Oracle} (h : DecidesEveryCE A C) :
    Below (jumpOracle A) C := by
  have hh := h searchCode.encode
  rw [halting_domain] at hh
  simpa [Decides,Below] using hh

theorem complete_decision_lower {A C : Oracle} (_base : Below A C)
    (h : DecidesEveryCE A C) : Below (jumpOracle A) C :=
  complete_decision_lower_core h

theorem next_jump_residual (A : Oracle) :
    ¬Below (jumpOracle (jumpOracle A)) (jumpOracle A) :=
  jump_not_below (jumpOracle A)

noncomputable def iterateJump : Nat → Oracle → Oracle
  | 0,A => A
  | n+1,A => jumpOracle (iterateJump n A)

theorem every_finite_stage_nonfinal (n : Nat) (A : Oracle) :
    Below (iterateJump n A) (iterateJump (n+1) A) ∧
    ¬Below (iterateJump (n+1) A) (iterateJump n A) :=
  ⟨base_below_jump _,jump_not_below _⟩

/-- Finitary and uniformly enumerable does not entail decidable membership. -/
theorem jump_complete_closure_is_strict (A : Oracle) :
    closure (presentedRules false A nullaryRuleCode.encode) (∅:Set Nat)=Halting A ∧
    ¬Decides A (closure (presentedRules false A nullaryRuleCode.encode) (∅:Set Nat)) := by
  rw [coded_complete_finitary_closure]
  exact ⟨rfl,strict A⟩
end
end EffectiveReceipts.Effective.Jump
