import EffectiveReceipts.Effective.ClosureCompiler
import EffectiveReceipts.Continuity

/-! Successful finite-use replay is operational. Monotonicity is needed only
for upward transport and the enumeration-operator representation. The set
argument ranges over ALL subsets of Nat, not merely computable subsets. -/
namespace EffectiveReceipts.Effective
open OracleCode GeneratedEquations

noncomputable def setOracle (X : Set Nat) : Oracle := by
  classical
  exact fun n => decide (n ∈ X)

@[simp] theorem setOracle_membership (X : Set Nat) (n : Nat) :
    setOracle X n=true ↔ n∈X := by
  classical
  simp [setOracle]

@[simp] theorem setOracle_finset (F : Finset Nat) :
    setOracle (F : Set Nat)=finiteOracle F := by
  classical
  funext n;simp [setOracle,finiteOracle]

/-- The only noncomputable operation here is choosing the characteristic oracle
of an arbitrary mathematical set; the program never constructs that oracle. -/
noncomputable def positiveOperator (A : Oracle) (p : Nat) (X : Set Nat) : Set Nat :=
  domain (oracleJoin A (setOracle X)) p

/-- This theorem constructs the finite set from the actual successful trace.
It requires NO monotonicity of the semidecision predicate. -/
theorem positive_finite_use (A : Oracle) (p r : Nat) (X : Set Nat)
    (hr : r∈positiveOperator A p X) :
    ∃F : Finset Nat, (↑F : Set Nat)⊆X ∧ r∈positiveOperator A p (↑F : Set Nat) := by
  classical
  obtain ⟨fuel,y,hy⟩ := hr
  cases hs : run (oracleJoin A (setOracle X)) fuel (codeOfIndex p) r with
  | pending s qs k => simp [evalBounded,output?,hs] at hy
  | done z qs k =>
      refine ⟨positiveUse qs,?_,?_⟩
      · intro i hi
        exact (setOracle_membership X i).mp (positiveUse_subset hs i hi)
      · have ht := positive_run_on_finite_use hs
        refine ⟨fuel,z,?_⟩
        simpa [positiveOperator,evalBounded,setOracle_finset,output?] using
          congrArg output? ht

/-- A program may semidecide a nonmonotone set transformer. Monotonicity is an
additional semantic hypothesis on the WHOLE set space. -/
theorem positive_finite_character (A : Oracle) (p : Nat)
    (hm : Monotone (positiveOperator A p)) (X : Set Nat) (r : Nat) :
    r∈positiveOperator A p X ↔
      ∃F : Finset Nat, (↑F : Set Nat)⊆X ∧ r∈positiveOperator A p (↑F : Set Nat) := by
  constructor
  · exact positive_finite_use A p r X
  · rintro ⟨F,hF,hr⟩
    exact hm hF hr

theorem positive_directed_union {ι : Type} (A : Oracle) (p : Nat)
    (hm : Monotone (positiveOperator A p)) (B : ι→Set Nat)
    (hne : Nonempty ι) (hd : DirectedFamily B) :
    positiveOperator A p (familyUnion B)=
      familyUnion (fun i=>positiveOperator A p (B i)) := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨F,hF,hproof⟩ := positive_finite_use A p r (familyUnion B) hr
    obtain ⟨i,hi⟩ := finite_subset_directed_member B hne hd F hF
    exact ⟨i,hm hi hproof⟩
  · rintro ⟨i,hi⟩
    have hsub : B i ⊆ familyUnion B := by
      intro x hx
      exact ⟨i, hx⟩
    exact hm hsub hi

/-- Actual adapter to the pinned Mathlib ScottContinuous definition. -/
theorem positive_scott_continuous (A : Oracle) (p : Nat)
    (hm : Monotone (positiveOperator A p)) : ScottContinuous (positiveOperator A p) := by
  classical
  intro D hne hdir a ha
  let B : {X : Set Nat // X∈D}→Set Nat := fun i=>i.val
  have hn : Nonempty {X : Set Nat // X∈D} := by
    obtain ⟨X,hX⟩ := hne;exact ⟨⟨X,hX⟩⟩
  have hd : DirectedFamily B := by
    intro i j
    obtain ⟨K,hK,hi,hj⟩ := hdir i.val i.property j.val j.property
    exact ⟨⟨K,hK⟩,hi,hj⟩
  have hu : a=familyUnion B := by
    apply Set.Subset.antisymm
    · apply ha.2
      intro X hX x hx;exact ⟨⟨X,hX⟩,hx⟩
    · rintro x ⟨i,hi⟩;exact ha.1 i.property hi
  constructor
  · rintro Y ⟨X,hX,rfl⟩;exact hm (ha.1 hX)
  · intro Y hY
    rw [hu,positive_directed_union A p hm B hn hd]
    rintro r ⟨i,hi⟩
    exact hY (Set.mem_image_of_mem (positiveOperator A p) i.property) hi

@[simp] theorem finite_rule_body_value (A : Oracle) (p mask r fuel : Nat) :
    Prim.eval A Generated.finiteRuleBody
      (Nat.pair (Nat.pair p (Nat.pair mask r)) fuel)=
      if succeeds (oracleJoin A (finiteOracle (Encoding.maskDecode mask))) p r fuel then 0 else 1 := by
  rw [finiteRuleBody_unfold]
  simp only [Prim.eval,eval_nonzero,eval_iszero,Nat.unpair_pair,bounded_observer_pair,adapt_finite]
  cases h : evalBounded (oracleJoin A (finiteOracle (Encoding.maskDecode mask))) p r fuel <;>
    simp [succeeds,h]

theorem finiteRuleCode_sem (A : Oracle) (p mask r : Nat) :
    sem A (finiteRuleCode p) (Nat.pair mask r)=
      sem A (.mu Generated.finiteRuleBody.toCode) (Nat.pair p (Nat.pair mask r)) := by
  simp [finiteRuleCode,sem,sem_quote,sem_ident]

/-- The rule enumerator uses a virtual finite-membership channel. No membership
oracle for the arbitrary X is present in the emitted H index. -/
theorem finite_rule_index_correct (A : Oracle) (p : Nat) (F : Finset Nat) (r : Nat) :
    Nat.pair (Encoding.finiteSetCode F) r∈domain A (finiteRuleIndex p) ↔
      r∈positiveOperator A p (↑F : Set Nat) := by
  rw [domain_iff_sem_dom]
  simp only [finiteRuleIndex,codeOfIndex_encode,finiteRuleCode_sem,total_search_domain,
    finite_rule_body_value,Encoding.maskDecode_finiteSetCode]
  constructor
  · rintro ⟨t,ht⟩
    have hs : succeeds (oracleJoin A (finiteOracle F)) p r t=true := by
      cases h : succeeds (oracleJoin A (finiteOracle F)) p r t <;> simp_all
    simpa [positiveOperator,setOracle_finset] using succeeds_sound hs
  · intro hr
    obtain ⟨t,ht⟩ := succeeds_complete (by simpa [positiveOperator,setOracle_finset] using hr)
    exact ⟨t,by simp [ht]⟩

noncomputable def representedRules (A : Oracle) (p : Nat) : RuleSystem Nat :=
  fun F r=>r∈positiveOperator A p (↑F : Set Nat)

/-- Effective finite-rule representation, with explicit ordinary index map. -/
theorem finite_rule_representation (A : Oracle) (p : Nat)
    (hm : Monotone (positiveOperator A p)) (X : Set Nat) :
    positiveOperator A p X=oneStep (representedRules A p) X := by
  ext r
  change r ∈ positiveOperator A p X ↔
    ∃ F : Finset Nat, r ∈ positiveOperator A p (F : Set Nat) ∧
      ∀ x ∈ F, x ∈ X
  constructor
  · intro hr
    obtain ⟨F, hF, hrF⟩ := (positive_finite_character A p hm X r).mp hr
    exact ⟨F, hrF, hF⟩
  · rintro ⟨F, hrF, hF⟩
    exact (positive_finite_character A p hm X r).mpr ⟨F, hF, hrF⟩

theorem represented_rules_effective (A : Oracle) (p : Nat) (F : Finset Nat) (r : Nat) :
    representedRules A p F r ↔
      Nat.pair (Encoding.finiteSetCode F) r∈domain A (finiteRuleIndex p) :=
  (finite_rule_index_correct A p F r).symm

/-! Monotonicity cannot be omitted from the upward representation direction. -/
noncomputable def negativeZeroOperator (X : Set Nat) : Set Nat := by
  classical
  exact if 0 ∈ X then ∅ else {0}

theorem negativeZero_not_monotone : ¬Monotone negativeZeroOperator := by
  intro h
  have hs : (∅ : Set Nat)⊆{0} := Set.empty_subset _
  have hz : 0∈negativeZeroOperator ∅ := by simp [negativeZeroOperator]
  have := h hs hz
  simpa [negativeZeroOperator] using this

end EffectiveReceipts.Effective
