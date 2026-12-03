import SelfCarried.General.Projection
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- Eventual perpetual presence implies membership in the recurrent set. -/
theorem Run.eventually_present_subset_rec
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (T : Finset C) (t₀ : Nat)
    (hsafe : ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t)) :
    T ⊆ ρ.Rec := by
  intro c hc
  apply (ρ.mem_Rec_iff c).mpr
  intro N
  refine ⟨max N t₀, le_max_left _ _, ?_⟩
  exact hsafe _ (le_max_right _ _) hc

/-- D1-T4.1 (⇒): self-carriage forces the target into the realized
sustainable core, with no capacity or lifetime lower bound. -/
theorem Operational.selfCarried_implies_sstar (O : Operational C R)
    (B T : Finset C) (h : O.SelfCarried B T) :
    T ⊆ O.rules.Sstar B := by
  obtain ⟨ρ, t₀, hsafe⟩ := h
  have hT : T ⊆ ρ.Rec := ρ.eventually_present_subset_rec T t₀ hsafe
  have hrec : ρ.Rec ⊆ O.rules.reachPlusFinset B := by
    intro c hc
    have hreach := ρ.rec_subset_reachPlus hc
    rw [← O.rules.reachPlusFinset_eq_ReachPlus B] at hreach
    exact hreach
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨ρ.Rec, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨hrec, ρ.rec_selfSupporting⟩⟩, hT hc⟩

/-- D1-T4.4: no nonempty target is self-carried from the empty seed. -/
theorem Operational.no_unseeded_nonempty_selfCarried (O : Operational C R)
    (T : Finset C) (hT : T.Nonempty) :
    ¬ O.SelfCarried ∅ T := by
  intro h
  have hsub := O.selfCarried_implies_sstar ∅ T h
  rw [O.rules.sstar_empty] at hsub
  obtain ⟨c, hc⟩ := hT
  simpa using hsub hc

/-- D1-T4S (⇒): sustained targets lie in the supplied realized core. -/
theorem Operational.sustained_implies_suppliedSupport (O : Operational C R)
    (B T X : Finset C) (hX : X ⊆ O.exterior)
    (h : O.Sustained B T X hX) :
    T ⊆ O.SuppliedSupport B X := by
  obtain ⟨ρ, t₀, hsafe⟩ := h
  have hT : T ⊆ ρ.Rec := ρ.eventually_present_subset_rec T t₀ hsafe
  have hrec : ρ.Rec ⊆ O.rules.reachPlusFinset (B ∪ X) := by
    intro c hc
    have hreach := ρ.rec_subset_supplied_reach hc
    rw [← O.rules.reachPlusFinset_eq_ReachPlus (B ∪ X)] at hreach
    exact hreach
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨ρ.Rec, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨hrec, ρ.rec_supplied_support⟩⟩, hT hc⟩

/-- With unbounded capacity, the maximal positional policy fires every
currently enabled rule. -/
def Operational.maxPolicy (O : Operational C R)
    (hcap : O.capacity = none) : PositionalPolicy O where
  choose := O.enabled
  admissible := by
    intro s
    constructor
    · exact Finset.Subset.rfl
    · intro k hk
      rw [hcap] at hk
      cases hk

/-- Each realized stage lies in the seed or in the rules producible
from that same stage. -/
theorem Rules.stagePlus_subset_seed_union_Gplus (Q : Rules C R)
    (B : Finset C) (n : Nat) :
    Q.stagePlus B n ⊆ B ∪ Q.Gplus (Q.stagePlus B n) := by
  induction n with
  | zero =>
      intro c hc
      exact Finset.mem_union.mpr (Or.inl hc)
  | succ n ih =>
      intro c hc
      have hinc : Q.stagePlus B n ⊆ Q.stagePlus B (n+1) := by
        intro x hx
        exact Finset.mem_union.mpr (Or.inl hx)
      rcases Finset.mem_union.mp hc with hold | hnew
      · rcases Finset.mem_union.mp (ih hold) with hB | hG
        · exact Finset.mem_union.mpr (Or.inl hB)
        · exact Finset.mem_union.mpr
            (Or.inr (Q.Gplus_mono_plain hinc hG))
      · exact Finset.mem_union.mpr
          (Or.inr (Q.Gplus_mono_plain hinc hnew))

/-- An element of the next stage is either a seed or is produced by
the current stage. -/
theorem Rules.stagePlus_succ_subset_seed_union_Gplus (Q : Rules C R)
    (B : Finset C) (n : Nat) :
    Q.stagePlus B (n+1) ⊆ B ∪ Q.Gplus (Q.stagePlus B n) := by
  intro c hc
  rcases Finset.mem_union.mp hc with hold | hnew
  · exact Q.stagePlus_subset_seed_union_Gplus B n hold
  · exact Finset.mem_union.mpr (Or.inr hnew)

/-- Under the maximal policy, every realized stage through the first
plateau is present at its corresponding round. -/
theorem Operational.max_stage_present (O : Operational C R)
    (hcap : O.capacity = none) (B : Finset C)
    (hseed : ∀ b ∈ B, O.rules.hPlus B + 1 ≤ O.lifetime b) :
    ∀ j, j ≤ O.rules.hPlus B →
      O.rules.stagePlus B j ⊆
        O.present (O.trajectory B (Contract.empty O) (O.maxPolicy hcap) j) := by
  intro j
  induction j with
  | zero =>
      intro _ c hc
      change c ∈ B at hc
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 0 < (if c ∈ B then O.lifetime c else 0)
      simp only [if_pos hc]
      have := O.lifetime_pos c
      omega
  | succ j ih =>
      intro hj c hc
      let π := O.maxPolicy hcap
      let s := O.trajectory B (Contract.empty O) π j
      have hprev := ih (by omega)
      have hnext : O.trajectory B (Contract.empty O) π (j+1) =
          O.step s (π.choose s) ∅ := rfl
      rw [hnext]
      rcases Finset.mem_union.mp
        (O.rules.stagePlus_succ_subset_seed_union_Gplus B j hc) with hb | hg
      · have hage := (O.runOfPolicy B (Contract.empty O) π).seed_age c hb (j+1)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change 0 < O.step s (π.choose s) ∅ c
        have heq : O.step s (π.choose s) ∅ c =
            (O.runOfPolicy B (Contract.empty O) π).states (j+1) c := rfl
        rw [heq]
        have hL := hseed c hb
        omega
      · obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hg
        have hen : r ∈ O.enabled s := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (Finset.mem_filter.mp hr).2.trans hprev
        have hout : c ∈ (π.choose s).image O.rules.output := by
          exact Finset.mem_image.mpr ⟨r, hen, ho⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hm : c ∈ (π.choose s).image O.rules.output ∪ (∅ : Finset C) :=
          Finset.mem_union.mpr (Or.inl hout)
        simp only [Operational.step, if_pos hm]
        have := O.lifetime_pos c
        omega

/-- D1-T4.2(c): the maximal policy enters the positive certificate at
the first realized plateau and keeps the sustainable core present. -/
theorem Operational.max_certificate (O : Operational C R)
    (hcap : O.capacity = none) (B T : Finset C)
    (hseed : ∀ b ∈ B, O.rules.hPlus B + 1 ≤ O.lifetime b)
    (hT : T ⊆ O.rules.Sstar B) :
    let π := O.maxPolicy hcap
    let V : Set (State C) := {s | O.rules.Sstar B ⊆ O.present s}
    O.trajectory B (Contract.empty O) π (O.rules.hPlus B) ∈ V ∧
    (∀ s ∈ V, O.step s (π.choose s) ∅ ∈ V) ∧
    (∀ s ∈ V, T ⊆ O.present s) := by
  dsimp
  constructor
  · have hstage := O.max_stage_present hcap B hseed (O.rules.hPlus B) (le_refl _)
    rw [O.rules.stagePlus_at_hPlus_eq_reachPlusFinset B] at hstage
    exact (O.rules.sstar_subset_reachPlusFinset B).trans hstage
  constructor
  · intro s hs c hc
    have hg := O.rules.sstar_selfSupporting B hc
    obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hg
    have hen : r ∈ O.enabled s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (Finset.mem_filter.mp hr).2.trans hs
    have hout : c ∈ ((O.maxPolicy hcap).choose s).image O.rules.output :=
      Finset.mem_image.mpr ⟨r, hen, ho⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hm : c ∈ ((O.maxPolicy hcap).choose s).image O.rules.output ∪
        (∅ : Finset C) := Finset.mem_union.mpr (Or.inl hout)
    simp only [Operational.step, if_pos hm]
    have := O.lifetime_pos c
    omega
  · intro s hs
    exact hT.trans hs

/-- D1-T4.1 (⇐): maximal firing sustains the realized core once
the initial seed lives through the first realized plateau. -/
theorem Operational.sstar_implies_selfCarried (O : Operational C R)
    (hcap : O.capacity = none) (B T : Finset C)
    (hseed : ∀ b ∈ B, O.rules.hPlus B + 1 ≤ O.lifetime b)
    (hT : T ⊆ O.rules.Sstar B) : O.SelfCarried B T := by
  let π := O.maxPolicy hcap
  let V : Set (State C) := {s | O.rules.Sstar B ⊆ O.present s}
  obtain ⟨hstart, hstep, hsafe⟩ := O.max_certificate hcap B T hseed hT
  exact O.positive_certificate B T π (O.rules.hPlus B) V hstart hstep hsafe

/-- The supplied sustainable core lies in realized closure from the
seed plus supply. -/
theorem Operational.suppliedSupport_subset_reach (O : Operational C R)
    (B X : Finset C) :
    O.SuppliedSupport B X ⊆ O.rules.reachPlusFinset (B ∪ X) := by
  intro c hc
  obtain ⟨Y, hY, hcY⟩ := Finset.mem_biUnion.mp hc
  exact (Finset.mem_filter.mp hY).2.1 hcY

/-- The supplied sustainable core is postfixed under realized production
plus supply. -/
theorem Operational.suppliedSupport_postfixed (O : Operational C R)
    (B X : Finset C) :
    O.SuppliedSupport B X ⊆
      O.rules.Gplus (O.SuppliedSupport B X) ∪ X := by
  intro c hc
  obtain ⟨Y, hY, hcY⟩ := Finset.mem_biUnion.mp hc
  have hsub : Y ⊆ O.SuppliedSupport B X := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨Y, hY, hz⟩
  rcases Finset.mem_union.mp ((Finset.mem_filter.mp hY).2.2 hcY) with hg | hx
  · exact Finset.mem_union.mpr
      (Or.inl (O.rules.Gplus_mono_plain hsub hg))
  · exact Finset.mem_union.mpr (Or.inr hx)

/-- Under constant supply, realized stage `j` from `B ∪ X` is present
one round later through the first plateau. -/
theorem Operational.max_supply_stage_present (O : Operational C R)
    (hcap : O.capacity = none) (B X : Finset C)
    (hX : X ⊆ O.exterior)
    (hseed : ∀ b ∈ B, O.rules.hPlus (B ∪ X) + 2 ≤ O.lifetime b) :
    ∀ j, j ≤ O.rules.hPlus (B ∪ X) →
      O.rules.stagePlus (B ∪ X) j ⊆
        O.present (O.trajectory B (Contract.constant O X hX)
          (O.maxPolicy hcap) (j+1)) := by
  intro j
  induction j with
  | zero =>
      intro _ c hc
      change c ∈ B ∪ X at hc
      let π := O.maxPolicy hcap
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hc with hb | hx
      · have hage := (O.runOfPolicy B (Contract.constant O X hX) π).seed_age c hb 1
        have hL := hseed c hb
        change 0 < (O.runOfPolicy B (Contract.constant O X hX) π).states 1 c
        omega
      · have hm : c ∈ (π.choose (O.init B)).image O.rules.output ∪ X :=
          Finset.mem_union.mpr (Or.inr hx)
        change 0 < O.step (O.init B) (π.choose (O.init B)) X c
        simp only [Operational.step, if_pos hm]
        have := O.lifetime_pos c
        omega
  | succ j ih =>
      intro hj c hc
      let π := O.maxPolicy hcap
      let s := O.trajectory B (Contract.constant O X hX) π (j+1)
      have hprev := ih (by omega)
      have hnext : O.trajectory B (Contract.constant O X hX) π (j+2) =
          O.step s (π.choose s) X := rfl
      rw [hnext]
      rcases Finset.mem_union.mp
        (O.rules.stagePlus_succ_subset_seed_union_Gplus (B ∪ X) j hc)
        with hbase | hg
      · rcases Finset.mem_union.mp hbase with hb | hx
        · have hage := (O.runOfPolicy B (Contract.constant O X hX) π).seed_age
            c hb (j+2)
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          change 0 < O.step s (π.choose s) X c
          have heq : O.step s (π.choose s) X c =
              (O.runOfPolicy B (Contract.constant O X hX) π).states (j+2) c := rfl
          rw [heq]
          have hL := hseed c hb
          omega
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          have hm : c ∈ (π.choose s).image O.rules.output ∪ X :=
            Finset.mem_union.mpr (Or.inr hx)
          simp only [Operational.step, if_pos hm]
          have := O.lifetime_pos c
          omega
      · obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hg
        have hen : r ∈ O.enabled s := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (Finset.mem_filter.mp hr).2.trans hprev
        have hout : c ∈ (π.choose s).image O.rules.output :=
          Finset.mem_image.mpr ⟨r, hen, ho⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hm : c ∈ (π.choose s).image O.rules.output ∪ X :=
          Finset.mem_union.mpr (Or.inl hout)
        simp only [Operational.step, if_pos hm]
        have := O.lifetime_pos c
        omega

/-- D1-T4S (⇐): maximal firing and constant supply sustain every
target in supplied support under the exact `hPlus + 2` seed bound. -/
theorem Operational.suppliedSupport_implies_sustained (O : Operational C R)
    (hcap : O.capacity = none) (B T X : Finset C)
    (hX : X ⊆ O.exterior)
    (hseed : ∀ b ∈ B, O.rules.hPlus (B ∪ X) + 2 ≤ O.lifetime b)
    (hT : T ⊆ O.SuppliedSupport B X) :
    O.Sustained B T X hX := by
  let π := O.maxPolicy hcap
  let V : Set (State C) := {s | O.SuppliedSupport B X ⊆ O.present s}
  apply O.positive_supply_certificate B T X hX π
    (O.rules.hPlus (B ∪ X)+1) V
  · have hstage := O.max_supply_stage_present hcap B X hX hseed
      (O.rules.hPlus (B ∪ X)) (le_refl _)
    rw [O.rules.stagePlus_at_hPlus_eq_reachPlusFinset (B ∪ X)] at hstage
    exact (O.suppliedSupport_subset_reach B X).trans hstage
  · intro s hs c hc
    rcases Finset.mem_union.mp (O.suppliedSupport_postfixed B X hc) with hg | hx
    · obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hg
      have hen : r ∈ O.enabled s := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        exact (Finset.mem_filter.mp hr).2.trans hs
      have hout : c ∈ (π.choose s).image O.rules.output :=
        Finset.mem_image.mpr ⟨r, hen, ho⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hm : c ∈ (π.choose s).image O.rules.output ∪ X :=
        Finset.mem_union.mpr (Or.inl hout)
      simp only [Operational.step, if_pos hm]
      have := O.lifetime_pos c
      omega
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hm : c ∈ (π.choose s).image O.rules.output ∪ X :=
        Finset.mem_union.mpr (Or.inr hx)
      simp only [Operational.step, if_pos hm]
      have := O.lifetime_pos c
      omega
  · intro s hs
    exact hT.trans hs

end SelfCarried
