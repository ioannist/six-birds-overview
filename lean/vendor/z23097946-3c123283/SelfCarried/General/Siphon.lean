import SelfCarried.General.Support
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T2S.1: a siphon not seeded initially is never reached. -/
theorem Rules.siphon_avoids_reach (Q : Rules C R) (X B : Finset C)
    (hX : Q.Siphon X) (hB : (X ∩ B) = ∅) :
    ∀ x ∈ X, x ∉ Q.Reach B := by
  intro x hx hreach
  apply (Q.reach_least B (↑(Finset.univ \ X) : Set C)) at hreach
  · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hreach
    exact hreach hx
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hyX
    have : y ∈ X ∩ B := Finset.mem_inter.mpr ⟨hyX, hy⟩
    simpa [hB] using this
  · intro F y hr hF
    obtain ⟨r, rfl, rfl⟩ := hr
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hyX
    obtain ⟨p, hp⟩ := hX r hyX
    have hpX := (Finset.mem_inter.mp hp).2
    have hpF := (Finset.mem_inter.mp hp).1
    exact (Finset.mem_sdiff.mp (hF p hpF)).2 hpX

/-- D1-T2S.1, realized variant. -/
theorem Rules.realizedSiphon_avoids_reachPlus (Q : Rules C R) (X B : Finset C)
    (hX : Q.RealizedSiphon X) (hB : (X ∩ B) = ∅) :
    ∀ x ∈ X, x ∉ Q.ReachPlus B := by
  intro x hx hreach
  apply (Q.reachPlus_least B (↑(Finset.univ \ X) : Set C)) at hreach
  · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hreach
    exact hreach hx
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hyX
    have : y ∈ X ∩ B := Finset.mem_inter.mpr ⟨hyX, hy⟩
    simpa [hB] using this
  · intro F y hr hF
    obtain ⟨r, rfl, rfl⟩ := hr
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hyX
    obtain ⟨p, hp⟩ := hX r hyX
    exact (Finset.mem_sdiff.mp (hF p (Finset.mem_inter.mp hp).1)).2
      (Finset.mem_inter.mp hp).2

/-- D1-T2S.2: the complement of closure is a siphon. -/
theorem Rules.compl_reach_siphon (Q : Rules C R) (B : Finset C) :
    Q.Siphon (Finset.univ \ Q.reachFinset B) ∧
    ((Finset.univ \ Q.reachFinset B) ∩ B = ∅) := by
  constructor
  · intro r hr
    by_contra hn
    have hp : Q.premises r ⊆ Q.reachFinset B := by
      intro p hpr
      by_contra hnot
      have hi : p ∈ Q.premises r ∩ (Finset.univ \ Q.reachFinset B) := by
        simp [hpr, hnot]
      exact hn ⟨p, hi⟩
    have hclosed : Q.G (Q.reachFinset B) ⊆ Q.reachFinset B := by
      intro x hx
      have hh := Q.stage_at_card_plateau B
      have : x ∈ Q.stage B (Fintype.card C + 1) := by
        exact Finset.mem_union.mpr (Or.inr hx)
      simpa [Rules.reachFinset, hh] using this
    have hout : Q.output r ∈ Q.G (Q.reachFinset B) := by
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp⟩, rfl⟩
    exact (Finset.mem_sdiff.mp hr).2 (hclosed hout)
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hb : B ⊆ Q.reachFinset B := by
      intro y hy
      have : y ∈ Q.Reach B := (Q.reach_extensive_closed B).1 hy
      change y ∈ (↑(Q.reachFinset B) : Set C)
      rw [Q.reachFinset_eq_Reach B]
      exact this
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2
      (hb (Finset.mem_inter.mp hx).2)

/-- D1-T2S.2, realized variant. -/
theorem Rules.compl_reachPlus_realizedSiphon (Q : Rules C R) (B : Finset C) :
    Q.RealizedSiphon (Finset.univ \ Q.reachPlusFinset B) ∧
    ((Finset.univ \ Q.reachPlusFinset B) ∩ B = ∅) := by
  constructor
  · intro r hr
    by_contra hn
    have hp : Q.realizedPremises r ⊆ Q.reachPlusFinset B := by
      intro p hpr
      by_contra hnot
      exact hn ⟨p, by simp [hpr, hnot]⟩
    have hclosed : Q.Gplus (Q.reachPlusFinset B) ⊆ Q.reachPlusFinset B := by
      intro x hx
      have hh := Q.stagePlus_at_card_plateau B
      have : x ∈ Q.stagePlus B (Fintype.card C + 1) :=
        Finset.mem_union.mpr (Or.inr hx)
      simpa [Rules.reachPlusFinset, hh] using this
    have hout : Q.output r ∈ Q.Gplus (Q.reachPlusFinset B) := by
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp⟩, rfl⟩
    exact (Finset.mem_sdiff.mp hr).2 (hclosed hout)
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hb : B ⊆ Q.reachPlusFinset B := by
      intro y hy
      have : y ∈ Q.ReachPlus B := (Q.reachPlus_extensive_closed B).1 hy
      change y ∈ (↑(Q.reachPlusFinset B) : Set C)
      rw [Q.reachPlusFinset_eq_ReachPlus B]
      exact this
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2
      (hb (Finset.mem_inter.mp hx).2)

/-- D1-T2S.3: every siphon separating a point from reach meets the seed. -/
theorem Rules.mem_reach_iff_meets_siphons (Q : Rules C R) (B : Finset C) (x : C) :
    x ∈ Q.Reach B ↔
      ∀ X : Finset C, Q.Siphon X → x ∈ X → (X ∩ B).Nonempty := by
  constructor
  · intro hx X hX hxX
    by_contra hn
    exact Q.siphon_avoids_reach X B hX
      (Finset.not_nonempty_iff_eq_empty.mp hn) x hxX hx
  · intro h
    by_contra hx
    let X := Finset.univ \ Q.reachFinset B
    have hX := Q.compl_reach_siphon B
    have hxX : x ∈ X := by
      simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hfin
      apply hx
      change x ∈ (↑(Q.reachFinset B) : Set C) at hfin
      rw [Q.reachFinset_eq_Reach B] at hfin
      exact hfin
    have := h X hX.1 hxX
    rcases this with ⟨y, hy⟩
    change y ∈ (Finset.univ \ Q.reachFinset B) ∩ B at hy
    rw [hX.2] at hy
    simp at hy

/-- D1-T2S.3, realized version. -/
theorem Rules.mem_reachPlus_iff_meets_realizedSiphons (Q : Rules C R)
    (B : Finset C) (x : C) :
    x ∈ Q.ReachPlus B ↔
      ∀ X : Finset C, Q.RealizedSiphon X → x ∈ X → (X ∩ B).Nonempty := by
  constructor
  · intro hx X hX hxX
    by_contra hn
    exact Q.realizedSiphon_avoids_reachPlus X B hX
      (Finset.not_nonempty_iff_eq_empty.mp hn) x hxX hx
  · intro h
    by_contra hx
    let X := Finset.univ \ Q.reachPlusFinset B
    have hX := Q.compl_reachPlus_realizedSiphon B
    have hxX : x ∈ X := by
      simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hfin
      apply hx
      change x ∈ (↑(Q.reachPlusFinset B) : Set C) at hfin
      rw [Q.reachPlusFinset_eq_ReachPlus B] at hfin
      exact hfin
    have := h X hX.1 hxX
    rcases this with ⟨y, hy⟩
    change y ∈ (Finset.univ \ Q.reachPlusFinset B) ∩ B at hy
    rw [hX.2] at hy
    simp at hy

end SelfCarried
