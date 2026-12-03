import EffectiveReceipts.Effective.PositiveContinuity

/-! Phase-2 representation and upper bound only. Strict diagonalization,
noncomputability and iterated-jump nonfinality belong to Phase 5. -/
namespace EffectiveReceipts.Effective.Jump
open OracleCode
open EffectiveReceipts.Effective
open EffectiveReceipts.Effective.GeneratedEquations

/-- Paired universal halting, in the frozen index convention. -/
def Halting (A : Oracle) : Set Nat :=
  {n | (Nat.unpair n).2∈domain A (Nat.unpair n).1}

def searchCode : Code := .mu Generated.universalBody.toCode

def universalCode : Code :=
  .comp Generated.universalReadout.toCode (.pair ident searchCode)

@[simp] theorem universal_body_value (A : Oracle) (e x fuel : Nat) :
    Prim.eval A Generated.universalBody (Nat.pair (Nat.pair e x) fuel)=
      if succeeds A e x fuel then 0 else 1 := by
  rw [universalBody_unfold]
  simp only [Prim.eval,eval_iszero,eval_nonzero,Nat.unpair_pair,bounded_observer_pair,adapt_direct]
  cases h : evalBounded A e x fuel <;> simp [succeeds,h]

@[simp] theorem universal_readout_value (A : Oracle) (e x fuel : Nat) :
    Prim.eval A Generated.universalReadout (Nat.pair (Nat.pair e x) fuel)=
      match evalBounded A e x fuel with | none=>0 | some y=>y := by
  rw [universalReadout_unfold]
  simp only [Prim.eval,eval_pred,Nat.unpair_pair,bounded_observer_pair,adapt_direct]
  cases h : evalBounded A e x fuel <;> simp

theorem search_success (A : Oracle) (e x : Nat) :
    (sem A searchCode (Nat.pair e x)).Dom ↔ x∈domain A e := by
  rw [searchCode,total_search_domain]
  simp only [universal_body_value]
  constructor
  · rintro ⟨t,ht⟩
    have hs : succeeds A e x t=true := by cases h:succeeds A e x t <;> simp_all
    exact succeeds_sound hs
  · intro h
    obtain ⟨t,ht⟩ := succeeds_complete h
    exact ⟨t,by simp [ht]⟩

theorem search_result_halts {A e x t}
    (ht : t∈sem A searchCode (Nat.pair e x)) : succeeds A e x t=true := by
  have hp := Nat.rfind_spec ht
  simp only [sem,Prim.sem_toCode,universal_body_value] at hp
  cases hs:succeeds A e x t <;> simp_all

theorem bounded_result_sound {A e x t y} (h:evalBounded A e x t=some y) :
    y∈sem A (codeOfIndex e) x := by
  cases hr : run A t (codeOfIndex e) x with
  | pending s qs k => simp [evalBounded,output?,hr] at h
  | done z qs k =>
      have hz : z=y := by simpa [evalBounded,output?,hr] using h
      exact hz ▸ (run_correct A (codeOfIndex e) x z).mp ⟨t,qs,k,hr⟩

theorem universalCode_equation (A : Oracle) (a : Nat) :
    sem A universalCode a=
      (sem A searchCode a).map (fun t=>Prim.eval A Generated.universalReadout (Nat.pair a t)) := by
  apply Part.ext
  intro y
  simp [universalCode,sem,sem_ident,Prim.sem_toCode,searchCode,Part.mem_bind_iff,
    Part.mem_map_iff,eq_comm]

/-- A genuine relative universal evaluator, returning the target value, not just
some successful time bound. Invalid indices denote nowhere in both evaluators. -/
theorem universal_evaluation (A : Oracle) (e x : Nat) :
    sem A universalCode (Nat.pair e x)=sem A (codeOfIndex e) x := by
  apply Part.ext
  intro y
  rw [universalCode_equation,Part.mem_map_iff]
  constructor
  · rintro ⟨t,ht,he⟩
    have hs := search_result_halts ht
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hs
    have he' : z=y := by simpa [universal_readout_value,hz] using he
    exact he' ▸ bounded_result_sound hz
  · intro hy
    have hdom : x∈domain A e := (domain_iff_sem_dom A e x).mpr hy.1
    obtain ⟨t,ht⟩ := Part.dom_iff_mem.mp ((search_success A e x).mpr hdom)
    have hs := search_result_halts ht
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hs
    have he : z=y := Part.mem_unique (bounded_result_sound hz) hy
    exact ⟨t,ht,by simpa [universal_readout_value,hz] using he⟩

theorem halting_domain (A : Oracle) : domain A searchCode.encode=Halting A := by
  ext n
  rw [domain_iff_sem_dom,codeOfIndex_encode]
  simpa [Halting] using search_success A (Nat.unpair n).1 (Nat.unpair n).2

/-- The many-one reduction itself is ordinary primitive recursive. -/
def reduction (e x : Nat) : Nat := Nat.pair e x

theorem reduction_primitive_recursive (e : Nat) : Nat.Primrec (reduction e) := by
  have h := Prim.eval_primrec (.pair (quotePrim e) DSL.ident)
    (by simp [Prim.noAsk,quotePrim_pure,DSL.ident]) (fun _=>false)
  simpa [Prim.eval,reduction] using h

theorem ce_upper (A : Oracle) (e x : Nat) :
    x∈domain A e ↔ reduction e x∈Halting A := by
  simp [reduction,Halting]

noncomputable def jumpOracle (A : Oracle) : Oracle := by
  classical
  exact fun n => decide (n ∈ Halting A)

def jumpMembershipCode (e : Nat) : Code := .comp .ask (.pair (quote e) ident)

theorem jump_membership_decides (A : Oracle) (e x : Nat) :
    sem (jumpOracle A) (jumpMembershipCode e) x=
      Part.some (bit (jumpOracle A (Nat.pair e x))) := by
  classical
  simp [jumpMembershipCode,sem,sem_quote,sem_ident,jumpOracle,bit,Halting]

theorem closure_many_one_upper (A : Oracle) (g b r : Nat) :
    r∈closure (presentedRules false A g) (domain A b) ↔
      Nat.pair (u g b) r∈Halting A := by
  rw [uniform_indexed_closure]
  exact ce_upper A (u g b) r

/-- Partial branches compiled using primitive recursion on a Boolean guard.
Only the selected branch is evaluated. -/
private def codeGuardInput (c : Prim) : Prim :=
  .pair DSL.ident (.comp Generated.nonzero c)

def codeGuard (c : Prim) (p : Code) : Code :=
  .comp (.prec .zero (.comp p .left))
    (codeGuardInput c).toCode

def codeChoose (c : Prim) (yes no : Code) : Code :=
  .comp Generated.add.toCode (.pair (codeGuard c yes)
    (codeGuard (.comp Generated.iszero c) no))

theorem codeGuard_sem (A : Oracle) (c : Prim) (p : Code) (x : Nat) :
    sem A (codeGuard c p) x=
      if Prim.eval A c x=0 then Part.some 0 else sem A p x := by
  change (sem A (codeGuardInput c).toCode x).bind
      (sem A (.prec .zero (.comp p .left))) = _
  rw [Prim.sem_toCode]
  simp only [Part.bind_some]
  simp [codeGuardInput, Prim.eval, eval_nonzero, sem]
  by_cases hc : Prim.eval A c x = 0 <;> simp [hc]

theorem codeChoose_sem (A : Oracle) (c : Prim) (p q : Code) (x : Nat) :
    sem A (codeChoose c p q) x=
      if Prim.eval A c x=0 then sem A q x else sem A p x := by
  have hg := codeGuard_sem A c p x
  have hh := codeGuard_sem A (.comp Generated.iszero c) q x
  simp only [codeChoose,sem,Prim.sem_toCode,eval_add]
  rw [hg,hh]
  simp only [Prim.eval,eval_iszero]
  split_ifs <;>
    simp_all [Prim.sem_toCode,Part.bind_some_eq_map,Part.map_id']

/-- A single uniform program enumerates nullary halting rules. This is a
finitary rule family because every premise set is empty; its rule relation is
c.e., not assumed decidable in A. -/
private def nullaryCondition : Prim :=
  .comp Generated.iszero .left

private def nullaryYes : Code :=
  .comp searchCode .right

def nullaryRuleCode : Code :=
  codeChoose nullaryCondition nullaryYes nowhere

@[simp] private theorem eval_nullaryCondition (A : Oracle) (mask r : Nat) :
    Prim.eval A nullaryCondition (Nat.pair mask r) =
      if mask = 0 then 1 else 0 := by
  simp [nullaryCondition, Prim.eval, eval_iszero]

@[simp] private theorem nullaryYes_sem (A : Oracle) (mask r : Nat) :
    sem A nullaryYes (Nat.pair mask r) = sem A searchCode r := by
  simp [nullaryYes, sem]

def haltingRules (A : Oracle) : RuleSystem Nat :=
  fun F r=>F=∅ ∧ r∈Halting A

theorem mask_zero_iff (F : Finset Nat) : Encoding.finiteSetCode F=0 ↔ F=∅ := by
  constructor
  · intro h
    have := congrArg Encoding.maskDecode h
    simpa [Encoding.maskDecode_finiteSetCode,Encoding.maskDecode] using this
  · rintro rfl;simp [Encoding.finiteSetCode]

theorem nullaryRuleCode_sem (A : Oracle) (mask r : Nat) :
    sem A nullaryRuleCode (Nat.pair mask r)=
      if mask=0 then sem A searchCode r else Part.none := by
  rw [nullaryRuleCode, codeChoose_sem, eval_nullaryCondition,
    nullaryYes_sem, sem_nowhere]
  by_cases hm : mask = 0 <;> simp [hm]

theorem nullary_rule_effective (A : Oracle) (F : Finset Nat) (r : Nat) :
    Nat.pair (Encoding.finiteSetCode F) r∈domain A nullaryRuleCode.encode ↔
      haltingRules A F r := by
  rw [domain_iff_sem_dom,codeOfIndex_encode,nullaryRuleCode_sem]
  by_cases he : F=∅
  · subst F
    simp only [Encoding.finiteSetCode,Finset.sum_empty,if_pos rfl]
    simpa [Halting,haltingRules] using
      (search_success A (Nat.unpair r).1 (Nat.unpair r).2)
  · have hf := (mask_zero_iff F).not.mpr he
    simp [hf,haltingRules,he]

theorem complete_finitary_closure (A : Oracle) :
    closure (haltingRules A) (∅ : Set Nat)=Halting A := by
  apply Set.Subset.antisymm
  · apply closure_least
    · exact Set.empty_subset _
    · intro F r hg hp;exact hg.2
  · intro r hr
    apply (mem_closure_iff_derivable _ _ _).mpr
    exact derivable_rule ∅ r ⟨rfl,hr⟩ (by simp)

/-- Same representation theorem stated with the ACTUAL rule code and frozen
rule-input serialization. -/
theorem coded_complete_finitary_closure (A : Oracle) :
    closure (presentedRules false A nullaryRuleCode.encode) (∅ : Set Nat)=Halting A := by
  have hr : presentedRules false A nullaryRuleCode.encode=haltingRules A := by
    funext F r
    exact propext (nullary_rule_effective A F r)
  rw [hr,complete_finitary_closure]

end EffectiveReceipts.Effective.Jump
