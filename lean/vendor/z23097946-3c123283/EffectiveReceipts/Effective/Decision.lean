import EffectiveReceipts.Effective.Jump
import EffectiveReceipts.Landing.OneCall

/-! Actual relative decision/semidecision programs. Parallel here means
bounded dovetailing, not parallel machine hardware. None is a pending bounded
observation, never a negative answer to an unbounded membership question. -/
namespace EffectiveReceipts.Effective.Decision
open OracleCode EffectiveReceipts.Effective

noncomputable def setOracle (S : Set Nat) : Oracle := by
  classical
  exact fun x=>decide (x∈S)

@[simp] theorem setOracle_true (S : Set Nat) (x : Nat) :
    setOracle S x=true ↔ x∈S := by
  classical
  simp [setOracle]

/-- P is c.e. in exactly the already frozen indexed evaluator. -/
def CE (A : Oracle) (S : Set Nat) : Prop := ∃e,domain A e=S

/-- Exact total Boolean-valued decision; no finite-fuel convention. -/
def Decides (A : Oracle) (S : Set Nat) : Prop :=
  ∃p : Code, sem A p=characteristic (setOracle S)

/-- Read the direction carefully: target B is computable using source A. -/
def Below (B A : Oracle) : Prop := ∃p : Code,sem A p=characteristic B

theorem below_iff_recursiveIn (A B : Oracle) :
    Below B A ↔ RecursiveIn {characteristic A} (characteristic B) :=
  (OracleCode.recursiveIn_iff_denotable A (characteristic B)).symm

theorem below_refl (A : Oracle) : Below A A := ⟨.ask,rfl⟩

theorem below_trans {A B C : Oracle} (ab : Below A B) (bc : Below B C) : Below A C := by
  obtain ⟨p,hp⟩ := ab
  obtain ⟨q,hq⟩ := bc
  exact ⟨Landing.replaceAsk q p,(Landing.replaceAsk_sem B C q hq p).trans hp⟩

/-- Phase4 strict conditional semantics with an exact Boolean test. -/
theorem choose_bit {A : Oracle} {test p q : Code} {x : Nat} {b : Bool}
    (ht : sem A test x=Part.some (bit b)) :
    sem A (Landing.choose test p q) x=if b then sem A q x else sem A p x := by
  unfold Landing.choose
  simp only [sem,sem_ident,ht,Part.bind_some,Part.map_some]
  cases b <;>
    simp [Landing.branch,Landing.guard,Landing.notBit,sem,sem_ident,bit,Part.bind_assoc]

/-- A semidecider from a total Boolean decider: only the true branch halts. -/
def acceptCode (p : Code) : Code := Landing.choose p nowhere .zero

theorem acceptCode_domain (A : Oracle) (p : Code) (S : Set Nat)
    (hp : sem A p=characteristic (setOracle S)) :
    domain A (acceptCode p).encode=S := by
  classical
  ext x
  rw [domain_iff_sem_dom,codeOfIndex_encode]
  have ht : sem A p x=Part.some (bit (setOracle S x)) := congrFun hp x
  rw [acceptCode,choose_bit ht]
  by_cases hx : x∈S <;> simp [setOracle,hx,sem,sem_nowhere]

theorem decidable_implies_ce {A S} (h : Decides A S) : CE A S := by
  obtain ⟨p,hp⟩ := h
  exact ⟨(acceptCode p).encode,acceptCode_domain A p S hp⟩

/-- A bounded success flag on input pair(x,t). The compiled observer returns
0 on pending/invalid and y+1 on successful value y; zero output still succeeds. -/
def hit (e : Nat) : Prim :=
  .comp Generated.nonzero
    (.comp Generated.boundedObserver
      (.pair .zero (.pair (quotePrim e) (.pair .left .right))))

@[simp] theorem hit_value (A : Oracle) (e x t : Nat) :
    Prim.eval A (hit e) (Nat.pair x t)=if succeeds A e x t then 1 else 0 := by
  simp only [hit,Prim.eval,quotePrim_value,Nat.unpair_pair,
    bounded_observer_pair,adapt_direct,eval_nonzero]
  cases h : evalBounded A e x t <;> simp [succeeds,h]

def raceBody (e f : Nat) : Prim :=
  .comp Generated.iszero (.comp Generated.add (.pair (hit e) (hit f)))

def raceSearch (e f : Nat) : Code := .mu (raceBody e f).toCode

/-- Return one iff the positive enumerator has halted at the first joint
success stage. If the domains overlap, positive wins; decision theorems require
complementarity and do not use this tie convention as a soundness assumption. -/
def raceCode (e f : Nat) : Code :=
  .comp (hit e).toCode (.pair ident (raceSearch e f))

@[simp] theorem race_body_value (A : Oracle) (e f x t : Nat) :
    Prim.eval A (raceBody e f) (Nat.pair x t)=
      if succeeds A e x t || succeeds A f x t then 0 else 1 := by
  simp only [raceBody,Prim.eval,eval_iszero,eval_add,hit_value]
  cases h : succeeds A e x t <;> cases k : succeeds A f x t <;> simp

theorem raceSearch_domain (A : Oracle) (e f x : Nat) :
    (sem A (raceSearch e f) x).Dom ↔ x∈domain A e ∨ x∈domain A f := by
  rw [raceSearch,total_search_domain]
  constructor
  · rintro ⟨t,ht⟩
    rw [race_body_value] at ht
    cases he : succeeds A e x t <;> cases hf : succeeds A f x t <;> simp_all
    all_goals first | exact Or.inl (succeeds_sound he) | exact Or.inr (succeeds_sound hf)
  · rintro (he|hf)
    · obtain ⟨t,ht⟩ := succeeds_complete he
      exact ⟨t,by simp [race_body_value,ht]⟩
    · obtain ⟨t,ht⟩ := succeeds_complete hf
      exact ⟨t,by simp [race_body_value,ht]⟩

theorem race_stage {A e f x t} (h : t∈sem A (raceSearch e f) x) :
    succeeds A e x t=true ∨ succeeds A f x t=true := by
  have hs := Nat.rfind_spec h
  simp only [raceSearch,sem,Prim.sem_toCode] at hs
  rw [Part.mem_map_iff] at hs
  obtain ⟨v,hv,hv0⟩ := hs
  have hveq : v = Prim.eval A (raceBody e f) (Nat.pair x t) := by
    simpa using hv
  subst v
  have hh : Prim.eval A (raceBody e f) (Nat.pair x t)=0 :=
    of_decide_eq_true hv0
  rw [race_body_value] at hh
  cases he : succeeds A e x t <;> cases hf : succeeds A f x t <;> simp_all

theorem race_decides {A : Oracle} {S : Set Nat} {e f : Nat}
    (he : domain A e=S) (hf : domain A f=Sᶜ) :
    sem A (raceCode e f)=characteristic (setOracle S) := by
  classical
  funext x
  have hd : (sem A (raceSearch e f) x).Dom :=
    (raceSearch_domain A e f x).mpr (by rw [he,hf]; exact Classical.em (x∈S))
  obtain ⟨t,ht⟩ := Part.dom_iff_mem.mp hd
  have hr := race_stage ht
  have hv : Prim.eval A (hit e) (Nat.pair x t)=bit (setOracle S x) := by
    rw [hit_value]
    by_cases hx : x∈S
    · have hn : succeeds A f x t≠true := by
        intro h; have := succeeds_sound h; rw [hf] at this; exact this hx
      have hp := hr.resolve_right hn
      simp [hp,setOracle,hx,bit]
    · have hn : succeeds A e x t≠true := by
        intro h; have := succeeds_sound h; rw [he] at this; exact hx this
      have hp : succeeds A e x t=false := Bool.eq_false_iff.mpr hn
      simp [hp,setOracle,hx,bit]
  have hs : sem A (raceSearch e f) x=Part.some t := Part.eq_some_iff.mpr ht
  simp [raceCode,sem,sem_ident,Prim.sem_toCode,hs,hv,characteristic]

theorem complementary_ce_decidable {A S} (pos : CE A S) (neg : CE A Sᶜ) :
    Decides A S := by
  obtain ⟨e,he⟩ := pos
  obtain ⟨f,hf⟩ := neg
  exact ⟨raceCode e f,race_decides he hf⟩

/-- Pullback by an ACTUAL total code; its profile/totality is not inferred from
an arbitrary mathematical function. -/
theorem ce_preimage {A : Oracle} {S : Set Nat} (h : CE A S)
    (p : Code) (f : Nat→Nat) (hp : ∀ x, sem A p x = Part.some (f x)) :
    CE A {x | f x∈S} := by
  obtain ⟨e,he⟩ := h
  refine ⟨(Code.comp (codeOfIndex e) p).encode,?_⟩
  ext x
  rw [domain_iff_sem_dom,codeOfIndex_encode]
  simp only [sem,hp,Part.bind_some]
  rw [←domain_iff_sem_dom,he]
  rfl
end EffectiveReceipts.Effective.Decision
