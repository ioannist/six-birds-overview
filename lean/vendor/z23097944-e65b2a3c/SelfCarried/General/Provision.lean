import SelfCarried.General.Siphon
import SelfCarried.Witnesses.T3
import BeforeBirds.Extension
import EffectiveReceipts.Support.Minimal
import ParetoGeometry.Front.Core
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T2.5: the three BBR provision flags are computed from D1 seed,
realized generators, and exterior provision. The other purchase fields are
fixed to false because BBR-T11 uses only these three flags. -/
def Rules.firstProductionAttempt (Q : Rules C R) (B Xext : Finset C) :
    BeforeBirds.PurchaseAttempt where
  kind := .semantic
  timing := .prospective
  admittedSeed := decide B.Nonempty
  reachableGenerator := decide (∃ r, Q.realizedPremises r ⊆ B)
  openExternalProvision := decide Xext.Nonempty
  sourceNamed := false
  sourceAccepted := false
  independenceSensitive := false
  independentRootsCertified := false
  commonOrigin := false
  behavioralNovelty := false
  bridgeAccepted := false
  auditAccepted := false
  executorNamed := false
  hiddenExecutor := false
  observerCostPositive := false
  observerNamed := false
  priceIsZero := false
  paid := false
  certifiedZeroCost := false
  residualsStatused := false
  nonclaimsAccounted := false
  notFreeBefore := false
  freeAfter := false
  notAvailableBefore := false
  availableAfter := false
  notRecognizedBefore := false
  recognizedAfter := false

/-- D1-T2.5: the generator flag is false at the null seed. -/
theorem Rules.no_empty_realized_generator (Q : Rules C R) :
    ¬ ∃ r, Q.realizedPremises r ⊆ (∅ : Finset C) := by
  rintro ⟨r, hr⟩
  have h : Q.realizer r ∈ Q.realizedPremises r := by
    simp [Rules.realizedPremises]
  simpa using hr h

/-- D1-T2.5: the BBR flags are all false exactly for empty seed and
empty exterior provision. -/
theorem Rules.firstProduction_flags_false_iff (Q : Rules C R)
    (B Xext : Finset C) :
    ((Q.firstProductionAttempt B Xext).admittedSeed = false ∧
      (Q.firstProductionAttempt B Xext).reachableGenerator = false ∧
      (Q.firstProductionAttempt B Xext).openExternalProvision = false) ↔
      B = ∅ ∧ Xext = ∅ := by
  constructor
  · rintro ⟨hB, _, hX⟩
    simp only [Rules.firstProductionAttempt, decide_eq_false_iff_not] at hB hX
    exact ⟨Finset.not_nonempty_iff_eq_empty.mp hB,
      Finset.not_nonempty_iff_eq_empty.mp hX⟩
  · rintro ⟨rfl, rfl⟩
    simp only [Rules.firstProductionAttempt, Finset.not_nonempty_empty,
      decide_false, true_and, decide_eq_false_iff_not]
    exact ⟨Q.no_empty_realized_generator, trivial⟩

/-- D1-T2.5: BBR-T11 rejects a first production with no D1 provision. -/
theorem Rules.no_first_purchase_without_provision (Q : Rules C R)
    (B Xext : Finset C) (hB : B = ∅) (hX : Xext = ∅) :
    ¬ BeforeBirds.PurchaseAttempt.Eligible (Q.firstProductionAttempt B Xext) := by
  obtain ⟨hs, hg, he⟩ := (Q.firstProduction_flags_false_iff B Xext).mpr ⟨hB, hX⟩
  exact BeforeBirds.BBR_T11_no_first_purchase_without_provision _ hs hg he

/-- Finite declared closure is monotone in the seed. -/
theorem Rules.reachFinset_mono_seed (Q : Rules C R) {B D : Finset C}
    (h : B ⊆ D) : Q.reachFinset B ⊆ Q.reachFinset D := by
  intro x hx
  have hreach : x ∈ Q.Reach B := by
    rw [← Q.reachFinset_eq_Reach B]
    exact hx
  have hreach' := Q.reach_mono_seed h hreach
  rw [← Q.reachFinset_eq_Reach D] at hreach'
  exact hreach'

theorem Rules.reachPlusFinset_mono_seed (Q : Rules C R) {B D : Finset C}
    (h : B ⊆ D) : Q.reachPlusFinset B ⊆ Q.reachPlusFinset D := by
  intro x hx
  have hreach : x ∈ Q.ReachPlus B := by
    rw [← Q.reachPlusFinset_eq_ReachPlus B]
    exact hx
  have hreach' := Q.reachPlus_mono_seed h hreach
  rw [← Q.reachPlusFinset_eq_ReachPlus D] at hreach'
  exact hreach'

/-- D1-T3.1: a seed reaches the target exactly when it hits every
target-intersecting siphon, after restriction to the admissible pool. -/
theorem Rules.seeds_iff_transversal (Q : Rules C R) (A T B : Finset C)
    (hBA : B ⊆ A) :
    T ⊆ Q.reachFinset B ↔
      ∀ H ∈ T3.siphonEdges Q A T, (B ∩ H).Nonempty := by
  constructor
  · intro hT H hH
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨hS, hXT⟩ := (Finset.mem_filter.mp hX).2
    obtain ⟨x, hx⟩ := hXT
    have hxT := (Finset.mem_inter.mp hx).2
    have hxR : x ∈ Q.Reach B := by
      rw [← Q.reachFinset_eq_Reach B]
      exact hT hxT
    obtain ⟨b, hb⟩ := (Q.mem_reach_iff_meets_siphons B x).mp hxR X hS
      (Finset.mem_inter.mp hx).1
    refine ⟨b, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).2, ?_⟩⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).1,
      hBA (Finset.mem_inter.mp hb).2⟩
  · intro hT x hxT
    have hmeet : ∀ X : Finset C, Q.Siphon X → x ∈ X → (X ∩ B).Nonempty := by
      intro X hX hxX
      have hXT : (X ∩ T).Nonempty :=
        ⟨x, Finset.mem_inter.mpr ⟨hxX, hxT⟩⟩
      have hH : X ∩ A ∈ T3.siphonEdges Q A T :=
        Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨hX, hXT⟩⟩, rfl⟩
      obtain ⟨b, hb⟩ := hT _ hH
      exact ⟨b, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1,
          (Finset.mem_inter.mp hb).1⟩⟩
    have hxR := (Q.mem_reach_iff_meets_siphons B x).mpr hmeet
    rw [← Q.reachFinset_eq_Reach B] at hxR
    exact hxR

/-- D1-T3.1: the feasible instance is exactly the one where the whole
admissible pool reaches the target. -/
theorem Rules.feasible_iff_pool_seeds (Q : Rules C R) (A T : Finset C) :
    (∃ B, T3.feasible Q A T B) ↔ T ⊆ Q.reachFinset A := by
  constructor
  · rintro ⟨B, hB, hT⟩
    exact hT.trans (Q.reachFinset_mono_seed hB)
  · intro h
    exact ⟨A, Finset.Subset.rfl, h⟩

/-- D1-T3.1: minimal feasible seeds are precisely minimal transversals. -/
theorem Rules.minimalSeeds_eq_minimalTransversals (Q : Rules C R)
    (A T : Finset C) :
    T3.minimalSeeds Q A T = T3.minimalTransversals Q A T := by
  ext B
  simp only [T3.minimalSeeds, T3.minimalTransversals,
    Finset.mem_filter, Finset.mem_univ, true_and, T3.feasible]
  constructor
  · rintro ⟨⟨hBA, hT⟩, hmin⟩
    refine ⟨hBA, (Q.seeds_iff_transversal A T B hBA).mp hT, ?_⟩
    intro D hDB hDA hD
    exact hmin D hDB ⟨hDA, (Q.seeds_iff_transversal A T D hDA).mpr hD⟩
  · rintro ⟨hBA, hT, hmin⟩
    refine ⟨⟨hBA, (Q.seeds_iff_transversal A T B hBA).mpr hT⟩, ?_⟩
    intro D hDB hfeas
    exact hmin D hDB hfeas.1
      ((Q.seeds_iff_transversal A T D hfeas.1).mp hfeas.2)

/-- D1-T3.2/I7: the D1 minimal-seed predicate is P12's minimal
feasible-subset predicate. -/
theorem Rules.mem_minimalSeeds_iff_P12 (Q : Rules C R) (A T B : Finset C) :
    B ∈ T3.minimalSeeds Q A T ↔
      EffectiveReceipts.Support.Minimal (T3.feasible Q A T) B := by
  simp only [T3.minimalSeeds, Finset.mem_filter, Finset.mem_univ, true_and,
    EffectiveReceipts.Support.Minimal]
  constructor
  · rintro ⟨hB, hmin⟩
    refine ⟨hB, ?_⟩
    intro D hDB hD
    by_contra hn
    exact hmin D (Finset.ssubset_iff_subset_ne.mpr
      ⟨hDB, fun h => hn h.symm.le⟩) hD
  · rintro ⟨hB, hmin⟩
    refine ⟨hB, ?_⟩
    intro D hDB hD
    exact hDB.ne (Finset.Subset.antisymm hDB.subset (hmin D hDB.subset hD))

/-- D1-T3.2/I7: every feasible seed contains a minimal feasible seed. -/
theorem Rules.minimalSeed_exists (Q : Rules C R) (A T : Finset C)
    {B : Finset C} (hB : T3.feasible Q A T B) :
    ∃ D, D ⊆ B ∧ D ∈ T3.minimalSeeds Q A T := by
  obtain ⟨D, hDB, hmin⟩ :=
    EffectiveReceipts.Support.minimal_subset (feasible := T3.feasible Q A T) hB
  exact ⟨D, hDB, (Q.mem_minimalSeeds_iff_P12 A T D).mpr hmin⟩

/-- D1-T3.2/I7: minimal feasible seeds form an inclusion antichain. -/
theorem Rules.minimalSeeds_antichain (Q : Rules C R) (A T : Finset C)
    {B D : Finset C} (hB : B ∈ T3.minimalSeeds Q A T)
    (hD : D ∈ T3.minimalSeeds Q A T) (hBD : B ⊆ D) : B = D :=
  EffectiveReceipts.Support.minimal_antichain
    ((Q.mem_minimalSeeds_iff_P12 A T B).mp hB)
    ((Q.mem_minimalSeeds_iff_P12 A T D).mp hD) hBD

/-- D1-T3.4: the realized sustainable core grows with its seed. -/
theorem Rules.sstar_mono_seed (Q : Rules C R) {B D : Finset C}
    (h : B ⊆ D) : Q.Sstar B ⊆ Q.Sstar D := by
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hreach, hsup⟩ := (Finset.mem_filter.mp hS).2
  exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨hreach.trans (Q.reachPlusFinset_mono_seed h), hsup⟩⟩,
    hxS⟩

/-- D1-T3.4: seeds meeting the sustainable-core criterion are upward
closed within the admissible pool. -/
theorem Rules.sstar_seed_upward (Q : Rules C R) (T : Finset C)
    {B D : Finset C} (hBD : B ⊆ D) (hT : T ⊆ Q.Sstar B) :
    T ⊆ Q.Sstar D :=
  hT.trans (Q.sstar_mono_seed hBD)

/-- D1-T3.4/I7: when the admissible pool satisfies the sustainable-core
criterion, an inclusion-minimal qualifying seed exists. -/
theorem Rules.sstar_minimal_seed_exists (Q : Rules C R) (A T : Finset C)
    (hA : T ⊆ Q.Sstar A) :
    ∃ B, B ⊆ A ∧ T ⊆ Q.Sstar B ∧
      ∀ D, D ⊂ B → ¬ T ⊆ Q.Sstar D := by
  obtain ⟨B, hBA, hmin⟩ :=
    EffectiveReceipts.Support.minimal_subset
      (feasible := fun S : Finset C => T ⊆ Q.Sstar S) hA
  refine ⟨B, hBA, hmin.1, ?_⟩
  intro D hDB hD
  exact hDB.ne (Finset.Subset.antisymm hDB.subset
    (hmin.2 D hDB.subset hD))

/-- D1-T3.3: the exact order properties used for positive additive prices. -/
class StrictPriceOrder (V : Type) [AddCommMonoid V] [PartialOrder V] where
  add_nonneg : ∀ {x y : V}, 0 ≤ x → 0 ≤ y → 0 ≤ x + y
  strict_increment : ∀ x y : V, 0 < y → x < x + y

namespace T3

variable {V : Type} [AddCommMonoid V] [PartialOrder V] [StrictPriceOrder V]

/-- D1-T3.3: additive seed price. -/
def additivePrice (π : C → V) (B : Finset C) : V := ∑ c ∈ B, π c

/-- D1-T3.3: no feasible seed has strictly lower vector price. -/
def PriceEfficient (Q : Rules C R) (A T : Finset C) (π : C → V)
    (B : Finset C) : Prop :=
  feasible Q A T B ∧ ∀ D, feasible Q A T D →
    ¬ additivePrice π D < additivePrice π B

private theorem sum_nonneg (π : C → V) (hπ : ∀ c, 0 ≤ π c)
    (B : Finset C) : 0 ≤ additivePrice π B := by
  induction B using Finset.induction_on with
  | empty => simp [additivePrice]
  | @insert c B hc ih =>
      rw [additivePrice, Finset.sum_insert hc]
      exact StrictPriceOrder.add_nonneg (hπ c) ih

private theorem sum_pos (π : C → V) (hπ : ∀ c, 0 ≤ π c ∧ 0 < π c)
    {B : Finset C} (hB : B.Nonempty) : 0 < additivePrice π B := by
  obtain ⟨c, hc⟩ := hB
  have hsum : additivePrice π B = π c + additivePrice π (B.erase c) := by
    simp [additivePrice, ← Finset.sum_erase_add _ _ hc, add_comm]
  rw [hsum]
  have hrest : 0 ≤ additivePrice π (B.erase c) :=
    sum_nonneg π (fun d => (hπ d).1) _
  have hstrict := StrictPriceOrder.strict_increment
    (additivePrice π (B.erase c)) (π c) (hπ c).2
  rw [add_comm] at hstrict
  exact lt_of_le_of_lt hrest hstrict

/-- Adding at least one positive price makes a strict increase. -/
theorem price_strict_of_ssubset (π : C → V)
    (hπ : ∀ c, 0 ≤ π c ∧ 0 < π c)
    {D B : Finset C} (hDB : D ⊂ B) :
    additivePrice π D < additivePrice π B := by
  have hsub : D ⊆ B := hDB.subset
  have hdiff : (B \ D).Nonempty := by
    obtain ⟨c, hcB, hcD⟩ := Finset.exists_of_ssubset hDB
    exact ⟨c, Finset.mem_sdiff.mpr ⟨hcB, hcD⟩⟩
  have hpos : 0 < additivePrice π (B \ D) := sum_pos π hπ hdiff
  have hinc := StrictPriceOrder.strict_increment
    (additivePrice π D) (additivePrice π (B \ D)) hpos
  have hsum := Finset.sum_sdiff (f := π) hsub
  have heq : additivePrice π B = additivePrice π D + additivePrice π (B \ D) := by
    simpa [additivePrice, add_comm] using hsum.symm
  rw [heq]
  exact hinc

/-- D1-T3.3: Pareto-efficient feasible seeds are inclusion-minimal. -/
theorem efficient_implies_minimal (Q : Rules C R) (A T : Finset C)
    (π : C → V) (hπ : ∀ c, 0 ≤ π c ∧ 0 < π c)
    {B : Finset C} (hB : PriceEfficient Q A T π B) :
    B ∈ minimalSeeds Q A T := by
  simp only [minimalSeeds, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hB.1, ?_⟩
  intro D hDB hD
  exact hB.2 D hD (price_strict_of_ssubset π hπ hDB)

/-- I12: the monoid's partial order as P13's explicit cost order. -/
def priceCostOrder : ParetoGeometry.CostOrder V where
  le := (· ≤ ·)
  refl := le_refl
  trans := fun hab hbc => le_trans hab hbc
  antisymm := fun hab hba => le_antisymm hab hba

/-- I12: D1's feasible seeds as a P13 candidate context. -/
def priceCandidateContext (Q : Rules C R) (A T : Finset C)
    (π : C → V) : ParetoGeometry.CandidateContext (Finset C) V where
  valid := feasible Q A T
  defined := fun _ => True
  goal := fun _ => True
  cost := additivePrice π

/-- I12: the finite list containing exactly the feasible seed candidates. -/
noncomputable def feasibleSeedList (Q : Rules C R) (A T : Finset C) :
    List (Finset C) :=
  (Finset.univ.filter (feasible Q A T)).toList

theorem mem_feasibleSeedList_iff (Q : Rules C R) (A T : Finset C)
    (B : Finset C) :
    B ∈ feasibleSeedList Q A T ↔ feasible Q A T B := by
  simp [feasibleSeedList]

theorem priceCostOrder_strict_iff (a b : V) :
    priceCostOrder.Strict a b ↔ a < b := by
  constructor
  · rintro ⟨hab,hn⟩
    apply (lt_iff_le_and_ne).mpr
    refine ⟨hab, ?_⟩
    intro he
    subst b
    exact hn le_rfl
  · intro h
    obtain ⟨hab,hne⟩ := (lt_iff_le_and_ne).mp h
    exact ⟨hab, fun hba => hne (le_antisymm hab hba)⟩

/-- I12/D1-T3.3: local price efficiency agrees exactly with P13's
`Front.Efficient` on the finite list of feasible seeds. -/
theorem priceEfficient_iff_P13 (Q : Rules C R) (A T : Finset C)
    (π : C → V) (B : Finset C) :
    PriceEfficient Q A T π B ↔
      ParetoGeometry.Front.Efficient priceCostOrder
        (priceCandidateContext Q A T π)
        (feasibleSeedList Q A T) B := by
  constructor
  · rintro ⟨hfeas,hundom⟩
    refine ⟨(mem_feasibleSeedList_iff Q A T B).mpr hfeas,
      ⟨hfeas, trivial, trivial⟩, ?_⟩
    intro D _ hD hstrict
    exact hundom D hD.1 ((priceCostOrder_strict_iff _ _).mp hstrict)
  · intro h
    refine ⟨h.feasible.1, ?_⟩
    intro D hD hlt
    exact h.undominated D
      ((mem_feasibleSeedList_iff Q A T D).mpr hD)
      ⟨hD,trivial,trivial⟩
      ((priceCostOrder_strict_iff _ _).mpr hlt)

/-- D1-T3.3 stated directly with P13's efficient front. -/
theorem P13_efficient_implies_minimal (Q : Rules C R) (A T : Finset C)
    (π : C → V) (hπ : ∀ c, 0 ≤ π c ∧ 0 < π c)
    {B : Finset C}
    (hB : ParetoGeometry.Front.Efficient priceCostOrder
      (priceCandidateContext Q A T π) (feasibleSeedList Q A T) B) :
    B ∈ minimalSeeds Q A T :=
  efficient_implies_minimal Q A T π hπ
    ((priceEfficient_iff_P13 Q A T π B).mpr hB)

end T3

end SelfCarried
