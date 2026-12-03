import SelfCarried.General.Closure
import BeforeBirds.Extension
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

theorem Rules.G_mono_plain (Q : Rules C R) : Monotone Q.G := by
  intro S T h x hx
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans h⟩, rfl⟩

theorem Rules.Gplus_mono_plain (Q : Rules C R) : Monotone Q.Gplus := by
  intro S T h x hx
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans h⟩, rfl⟩

/-- D1-T2.1: `Sup` supports each of its members and contains every
self-supporting set. -/
theorem Rules.sup_greatest (Q : Rules C R) :
    Q.SelfSupporting Q.Sup ∧ ∀ S, Q.SelfSupporting S → S ⊆ Q.Sup := by
  classical
  have great : ∀ S, Q.SelfSupporting S → S ⊆ Q.Sup := by
    intro S hS x hx
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hS⟩, hx⟩
  refine ⟨?_, great⟩
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  exact Q.G_mono_plain (great S (Finset.mem_filter.mp hS).2)
    ((Finset.mem_filter.mp hS).2 hxS)

/-- D1-T2.1: the greatest self-supporting set is a fixed point of `G`. -/
theorem Rules.sup_eq_G (Q : Rules C R) : Q.G Q.Sup = Q.Sup := by
  classical
  apply Finset.Subset.antisymm
  · have hsupport := (Q.sup_greatest).1
    have hg : Q.SelfSupporting (Q.G Q.Sup) := by
      intro x hx
      exact Q.G_mono_plain hsupport hx
    exact (Q.sup_greatest).2 _ hg
  · exact (Q.sup_greatest).1

/-- D1-T2.1: every fixed point is contained in `Sup`. -/
theorem Rules.fixed_le_sup (Q : Rules C R) (S : Finset C) (h : Q.G S = S) :
    S ⊆ Q.Sup :=
  (Q.sup_greatest).2 S (by intro x hx; rw [h]; exact hx)

/-- D1-T2.1, realized variant. -/
theorem Rules.supPlus_greatest (Q : Rules C R) :
    Q.RealizedSelfSupporting Q.SupPlus ∧
    ∀ S, Q.RealizedSelfSupporting S → S ⊆ Q.SupPlus := by
  classical
  have great : ∀ S, Q.RealizedSelfSupporting S → S ⊆ Q.SupPlus := by
    intro S hS x hx
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hS⟩, hx⟩
  refine ⟨?_, great⟩
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  exact Q.Gplus_mono_plain (great S (Finset.mem_filter.mp hS).2)
    ((Finset.mem_filter.mp hS).2 hxS)

/-- D1-T2.1: `SupPlus` is the greatest fixed point of realized production. -/
theorem Rules.supPlus_eq_Gplus (Q : Rules C R) : Q.Gplus Q.SupPlus = Q.SupPlus := by
  classical
  apply Finset.Subset.antisymm
  · have hsupport := (Q.supPlus_greatest).1
    have hg : Q.RealizedSelfSupporting (Q.Gplus Q.SupPlus) := by
      intro x hx
      exact Q.Gplus_mono_plain hsupport hx
    exact (Q.supPlus_greatest).2 _ hg
  · exact (Q.supPlus_greatest).1

theorem Rules.fixedPlus_le_supPlus (Q : Rules C R) (S : Finset C)
    (h : Q.Gplus S = S) : S ⊆ Q.SupPlus :=
  (Q.supPlus_greatest).2 S (by intro x hx; rw [h]; exact hx)

/-- D1-T2.2: absence of free rules is equivalent to no declared
generation from the empty seed. -/
theorem Rules.reach_empty_iff_no_free (Q : Rules C R) :
    Q.Reach ∅ = ∅ ↔ ∀ r, ¬ Q.Free r := by
  constructor
  · intro h r hr
    have hx : Q.output r ∈ Q.Reach ∅ := by
      apply (EffectiveReceipts.mem_closure_iff_derivable _ _ _).mpr
      apply EffectiveReceipts.derivable_rule ∅ _ ⟨r, hr, rfl⟩
      simp
    simpa [h] using hx
  · intro h
    change EffectiveReceipts.closure Q.declaredP12 (↑(∅ : Finset C) : Set C) = ∅
    rw [Finset.coe_empty]
    apply EffectiveReceipts.closure_empty_of_no_nullary
    intro x hx
    obtain ⟨r, hr, _⟩ := hx
    exact h r hr

/-- D1-T2.3: no rule has empty realized premises, so realized closure
from the empty seed is empty. -/
theorem Rules.reachPlus_empty (Q : Rules C R) : Q.ReachPlus ∅ = ∅ := by
  change EffectiveReceipts.closure Q.realizedP12 (↑(∅ : Finset C) : Set C) = ∅
  rw [Finset.coe_empty]
  apply EffectiveReceipts.closure_empty_of_no_nullary
  intro x hx
  obtain ⟨r, hr, _⟩ := hx
  have : Q.realizer r ∈ Q.realizedPremises r := by
    simp [Rules.realizedPremises]
  simpa [hr] using this

/-- D1-T2.3: the seedless sustainable core is empty. -/
theorem Rules.sstar_empty (Q : Rules C R) : Q.Sstar ∅ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  have hsub := (Finset.mem_filter.mp hS).2.1
  have he : Q.reachPlusFinset ∅ = ∅ := by
    apply Finset.coe_injective
    simpa only [Finset.coe_empty] using
      (Q.reachPlusFinset_eq_ReachPlus ∅).trans Q.reachPlus_empty
  simp only [he] at hsub
  simpa using hsub hxS

/-- D1-T2.1: unseeded declared reach is both self-supporting and closed. -/
theorem Rules.reach_empty_closedSelfSupporting (Q : Rules C R) :
    Q.ClosedSelfSupporting (Q.reachFinset ∅) := by
  constructor
  · intro x hx
    have hx' : x ∈ Q.Reach ∅ := by
      rw [← Q.reachFinset_eq_Reach ∅]
      exact hx
    obtain ⟨d⟩ := (Q.mem_reach_iff_derivable ∅ x).mp hx'
    cases d with
    | seed x h => simp at h
    | rule F x hr children =>
        obtain ⟨r, hF, ho⟩ := hr
        subst F
        subst x
        apply Finset.mem_image.mpr
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        intro p hp
        have hder : EffectiveReceipts.Derivable Q.declaredP12
            (↑(∅ : Finset C) : Set C) p := ⟨children ⟨p, hp⟩⟩
        have hreach := (Q.mem_reach_iff_derivable ∅ p).mpr hder
        rw [← Q.reachFinset_eq_Reach ∅] at hreach
        exact hreach
  · intro x hx
    have hx' : x ∈ EffectiveReceipts.oneStep Q.declaredP12
        (↑(Q.reachFinset ∅) : Set C) :=
      (mem_G_iff_oneStep Q (Q.reachFinset ∅) x).mp hx
    rw [Q.reachFinset_eq_Reach ∅] at hx'
    have hclosed := EffectiveReceipts.closure_ruleClosed Q.declaredP12
      (↑(∅ : Finset C) : Set C)
    obtain ⟨F, hg, hp⟩ := hx'
    have hreach := hclosed F x hg hp
    change x ∈ Q.Reach ∅ at hreach
    rw [← Q.reachFinset_eq_Reach ∅] at hreach
    exact hreach

/-- D1-T2.1: unseeded generated closure lies below greatest support. -/
theorem Rules.reach_empty_subset_sup (Q : Rules C R) :
    Q.reachFinset ∅ ⊆ Q.Sup :=
  (Q.sup_greatest).2 _ (Q.reach_empty_closedSelfSupporting).1

/-- D1-T2.1, realized version. -/
theorem Rules.reachPlus_empty_closedSelfSupporting (Q : Rules C R) :
    Q.RealizedSelfSupporting (Q.reachPlusFinset ∅) ∧
    Q.Gplus (Q.reachPlusFinset ∅) ⊆ Q.reachPlusFinset ∅ := by
  have he : Q.reachPlusFinset ∅ = ∅ := by
    apply Finset.coe_injective
    simpa only [Finset.coe_empty] using
      (Q.reachPlusFinset_eq_ReachPlus ∅).trans Q.reachPlus_empty
  constructor
  · simp [Rules.RealizedSelfSupporting, he]
  · intro x hx
    have hx' : x ∈ EffectiveReceipts.oneStep Q.realizedP12
        (↑(Q.reachPlusFinset ∅) : Set C) :=
      (mem_Gplus_iff_oneStep Q (Q.reachPlusFinset ∅) x).mp hx
    rw [Q.reachPlusFinset_eq_ReachPlus ∅] at hx'
    obtain ⟨F, hg, hp⟩ := hx'
    have hreach := (EffectiveReceipts.closure_ruleClosed Q.realizedP12
      (↑(∅ : Finset C) : Set C)) F x hg hp
    change x ∈ Q.ReachPlus ∅ at hreach
    rw [← Q.reachPlusFinset_eq_ReachPlus ∅] at hreach
    exact hreach

theorem Rules.reachPlus_empty_subset_supPlus (Q : Rules C R) :
    Q.reachPlusFinset ∅ ⊆ Q.SupPlus :=
  (Q.supPlus_greatest).2 _ (Q.reachPlus_empty_closedSelfSupporting).1

/-- The realized sustainable core supports every one of its members. -/
theorem Rules.sstar_selfSupporting (Q : Rules C R) (B : Finset C) :
    Q.RealizedSelfSupporting (Q.Sstar B) := by
  intro c hc
  obtain ⟨S, hS, hcS⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨_, hsupport⟩ := (Finset.mem_filter.mp hS).2
  have hsub : S ⊆ Q.Sstar B := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  exact Q.Gplus_mono_plain hsub (hsupport hcS)

/-- The realized sustainable core is a subset of the realized closure. -/
theorem Rules.sstar_subset_reachPlusFinset (Q : Rules C R) (B : Finset C) :
    Q.Sstar B ⊆ Q.reachPlusFinset B := by
  intro c hc
  obtain ⟨S, hS, hcS⟩ := Finset.mem_biUnion.mp hc
  exact (Finset.mem_filter.mp hS).2.1 hcS

end SelfCarried
