import SelfCarried.General.AuditBoundary
import SelfCarried.General.C2Adapter
import SelfCarried.General.Provision
import Mathlib.Data.NNRat.Defs

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- The anchored declared recurrence agrees with the inflationary stages. -/
theorem Rules.stage_succ_seed (Q : Rules C R) (B : Finset C) (k : ℕ) :
    Q.stage B (k + 1) = B ∪ Q.G (Q.stage B k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hG := Q.G_mono_plain (Q.stage_mono_index B (Nat.le_succ k))
      calc
        Q.stage B (k + 1 + 1) =
            (B ∪ Q.G (Q.stage B k)) ∪ Q.G (Q.stage B (k + 1)) := by
          rw [Rules.stage, ih]
        _ = B ∪ Q.G (Q.stage B (k + 1)) := by
          rw [Finset.union_assoc, Finset.union_eq_right.mpr hG]

/-- The anchored realized recurrence agrees with the inflationary stages. -/
theorem Rules.stagePlus_succ_seed (Q : Rules C R) (B : Finset C) (k : ℕ) :
    Q.stagePlus B (k + 1) = B ∪ Q.Gplus (Q.stagePlus B k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hG := Q.Gplus_mono_plain (Q.stagePlus_mono_index B (Nat.le_succ k))
      calc
        Q.stagePlus B (k + 1 + 1) =
            (B ∪ Q.Gplus (Q.stagePlus B k)) ∪
              Q.Gplus (Q.stagePlus B (k + 1)) := by
          rw [Rules.stagePlus, ih]
        _ = B ∪ Q.Gplus (Q.stagePlus B (k + 1)) := by
          rw [Finset.union_assoc, Finset.union_eq_right.mpr hG]

/-- Every sequence satisfying the anchored declared recursion is `stage`. -/
theorem Rules.recursion_eq_stage (Q : Rules C R) (B : Finset C)
    (S : ℕ → Finset C) (hzero : S 0 = B)
    (hsucc : ∀ k, S (k + 1) = B ∪ Q.G (S k)) : S = Q.stage B := by
  funext k
  induction k with
  | zero => exact hzero
  | succ k ih => rw [hsucc, ih, Q.stage_succ_seed]

/-- Every sequence satisfying the anchored realized recursion is `stagePlus`. -/
theorem Rules.recursion_eq_stagePlus (Q : Rules C R) (B : Finset C)
    (S : ℕ → Finset C) (hzero : S 0 = B)
    (hsucc : ∀ k, S (k + 1) = B ∪ Q.Gplus (S k)) : S = Q.stagePlus B := by
  funext k
  induction k with
  | zero => exact hzero
  | succ k ih => rw [hsucc, ih, Q.stagePlus_succ_seed]

/-- Finite-set declared closure is exactly P12 rule closure. -/
theorem Rules.ruleClosed_declared_iff (Q : Rules C R) (X : Finset C) :
    EffectiveReceipts.RuleClosed Q.declaredP12 (↑X : Set C) ↔ Q.G X ⊆ X := by
  rw [EffectiveReceipts.ruleClosed_iff_oneStep_subset]
  exact forall_congr' (fun x => by simp only [← mem_G_iff_oneStep Q X x, Finset.mem_coe])

/-- Finite-set realized closure is exactly P12 rule closure. -/
theorem Rules.ruleClosed_realized_iff (Q : Rules C R) (X : Finset C) :
    EffectiveReceipts.RuleClosed Q.realizedP12 (↑X : Set C) ↔ Q.Gplus X ⊆ X := by
  rw [EffectiveReceipts.ruleClosed_iff_oneStep_subset]
  exact forall_congr' (fun x => by simp only [← mem_Gplus_iff_oneStep Q X x, Finset.mem_coe])

/-- A realized-enabled rule is also declared-enabled. -/
theorem Rules.Gplus_subset_G (Q : Rules C R) (S : Finset C) :
    Q.Gplus S ⊆ Q.G S := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact Finset.subset_union_left.trans (Finset.mem_filter.mp hr).2

/-- Declared self-support is preserved by unions. -/
theorem Rules.selfSupporting_union (Q : Rules C R) {S T : Finset C}
    (hS : Q.SelfSupporting S) (hT : Q.SelfSupporting T) :
    Q.SelfSupporting (S ∪ T) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Q.G_mono_plain Finset.subset_union_left (hS hx)
  · exact Q.G_mono_plain Finset.subset_union_right (hT hx)

/-- Realized self-support is preserved by unions. -/
theorem Rules.realizedSelfSupporting_union (Q : Rules C R) {S T : Finset C}
    (hS : Q.RealizedSelfSupporting S) (hT : Q.RealizedSelfSupporting T) :
    Q.RealizedSelfSupporting (S ∪ T) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Q.Gplus_mono_plain Finset.subset_union_left (hS hx)
  · exact Q.Gplus_mono_plain Finset.subset_union_right (hT hx)

/-- A finite family of declared self-supporting sets has a self-supporting union. -/
theorem Rules.selfSupporting_biUnion (Q : Rules C R)
    (F : Finset (Finset C)) (hF : ∀ S ∈ F, Q.SelfSupporting S) :
    Q.SelfSupporting (F.biUnion id) := by
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  have hsub : S ⊆ F.biUnion id := fun y hy => Finset.mem_biUnion.mpr ⟨S, hS, hy⟩
  exact Q.G_mono_plain hsub (hF S hS hxS)

/-- A finite family of realized self-supporting sets has a self-supporting union. -/
theorem Rules.realizedSelfSupporting_biUnion (Q : Rules C R)
    (F : Finset (Finset C)) (hF : ∀ S ∈ F, Q.RealizedSelfSupporting S) :
    Q.RealizedSelfSupporting (F.biUnion id) := by
  intro x hx
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
  have hsub : S ⊆ F.biUnion id := fun y hy => Finset.mem_biUnion.mpr ⟨S, hS, hy⟩
  exact Q.Gplus_mono_plain hsub (hF S hS hxS)

/-- No capability outside realized reachability occurs in an empty-contract run. -/
theorem Run.not_present_of_not_reachPlus {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) {c : C}
    (hc : c ∉ O.rules.ReachPlus B) (t : ℕ) : c ∉ O.present (ρ.states t) :=
  fun h => hc (ρ.soundness_empty t h)

/-- The finite-set form of the general realized-reachability obstruction. -/
theorem Run.not_present_of_not_reachPlusFinset {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) {c : C}
    (hc : c ∉ O.rules.reachPlusFinset B) (t : ℕ) : c ∉ O.present (ρ.states t) := by
  apply ρ.not_present_of_not_reachPlus (t := t)
  rw [← O.rules.reachPlusFinset_eq_ReachPlus]
  exact hc

/-- Every empty-contract run from the empty seed has empty presence at every round. -/
theorem Run.present_empty_seed {O : Operational C R}
    (ρ : Run O ∅ (Contract.empty O)) (t : ℕ) : O.present (ρ.states t) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  have h := ρ.soundness_empty t hc
  rw [O.rules.reachPlus_empty] at h
  exact h

/-- A zero firing capacity cannot carry a nonempty target. -/
theorem Operational.capacity_zero_not_selfCarried (O : Operational C R)
    (hcap : O.capacity = some 0) (B T : Finset C) (hT : T.Nonempty) :
    ¬ O.SelfCarried B T := by
  intro hcarry
  have hd := O.density_necessity B T 0 hcap hcarry
  have hpos : (0 : ℚ) < ∑ c ∈ T, (1 : ℚ) / O.lifetime c := by
    apply Finset.sum_pos
    · intro c hc
      have hL := O.lifetime_pos c
      have : (0 : ℚ) < O.lifetime c := by exact_mod_cast (by omega : 0 < O.lifetime c)
      positivity
    · exact hT
  change (∑ c ∈ T, (1 : ℚ) / O.lifetime c) ≤ 0 at hd
  exact (not_lt_of_ge hd) hpos

/-- The nonempty round-robin cycle has the integer ceiling period. -/
theorem rrPeriod_eq_ceil_div (S : Finset C) (k : ℕ) (hk : 1 ≤ k)
    (hS : S.Nonempty) : rrPeriod S k = (S.card + k - 1) / k := by
  have hc := Finset.card_pos.mpr hS
  have heq : S.card + k - 1 = (S.card - 1) + k := by omega
  rw [heq, Nat.add_div_right _ (by omega)]
  rfl

/-- Pointwise natural-vector prices have strictly positive increments. -/
instance strictPriceOrderNatVector (k : ℕ) : StrictPriceOrder (Fin k → ℕ) where
  add_nonneg := by intro x y hx hy i; exact Nat.zero_le _
  strict_increment := by
    intro x y hy
    refine lt_iff_le_and_ne.mpr ⟨?_, ?_⟩
    · intro i; exact Nat.le_add_right _ _
    · intro heq
      have hzero : (0 : Fin k → ℕ) = y :=
        add_left_cancel (by simpa only [add_zero] using heq)
      exact (ne_of_lt hy) hzero

/-- Pointwise nonnegative-rational-vector prices have strictly positive increments. -/
instance strictPriceOrderNNRatVector (k : ℕ) : StrictPriceOrder (Fin k → ℚ≥0) where
  add_nonneg := by intro x y hx hy i; exact zero_le _
  strict_increment := by
    intro x y hy
    refine lt_iff_le_and_ne.mpr ⟨?_, ?_⟩
    · intro i; exact le_add_of_nonneg_right (zero_le _)
    · intro heq
      have hzero : (0 : Fin k → ℚ≥0) = y :=
        add_left_cancel (by simpa only [add_zero] using heq)
      exact (ne_of_lt hy) hzero

/-- Adding an available zero-price capability preserves efficiency but destroys
seed minimality. Only an additive commutative monoid and partial order are needed. -/
theorem T3.zero_price_insert_efficient_not_minimal
    {V : Type} [AddCommMonoid V] [PartialOrder V]
    (Q : Rules C R) (A T : Finset C) (π : C → V)
    {B : Finset C} {z : C} (hzA : z ∈ A) (hzprice : π z = 0)
    (hB : T3.PriceEfficient Q A T π B) (hzB : z ∉ B) :
    T3.PriceEfficient Q A T π (insert z B) ∧
      insert z B ∉ T3.minimalSeeds Q A T := by
  have hprice : T3.additivePrice π (insert z B) = T3.additivePrice π B := by
    simp [T3.additivePrice, Finset.sum_insert hzB, hzprice]
  have hfeas : T3.feasible Q A T (insert z B) :=
    ⟨Finset.insert_subset hzA hB.1.1,
      hB.1.2.trans (by
        intro c hc
        have hr := Q.reach_mono_seed (Finset.subset_insert z B)
        rw [← Q.reachFinset_eq_Reach B,
          ← Q.reachFinset_eq_Reach (insert z B)] at hr
        exact hr hc)⟩
  refine ⟨⟨hfeas, ?_⟩, ?_⟩
  · intro D hD
    rw [hprice]
    exact hB.2 D hD
  · intro hmin
    have hm := (Finset.mem_filter.mp hmin).2.2
    exact hm B (Finset.ssubset_insert hzB) hB.1

/-- Before acceptance, every incurred duty at the completion limit is open. -/
theorem Completion.limit_duty_open (Q : Rules C R) (A : AuditData C)
    (B : Finset C) (x : C) (hx : x ∈ (Completion.limit Q A B).Du) :
    (Completion.limit Q A B).OpenDuty x := by
  refine ⟨hx, ?_⟩
  rintro ⟨a, ha⟩
  simp [Completion.limit] at ha

/-- A reachable nonempty inventory under strict ascent has an undischarged record. -/
theorem Completion.nonempty_inventory_not_all_discharged
    (Q : Rules C R) (A : AuditData C) (B : Finset C) (D : Completion A)
    (hD : Completion.Reachable Q A B D) (hasc : A.StrictAscent)
    (hne : D.S.Nonempty) : ∃ x ∈ D.S, ¬ D.Discharged x := by
  obtain ⟨x, hx, htop⟩ := Finset.exists_mem_eq_sup D.S hne A.level
  exact ⟨x, hx, D.maximal_record_not_discharged Q A B hD hasc x hx htop.symm⟩

/-- The unrestricted C2 adapter exposes all admissible empty-contract moves
on the operational system's bounded state space. -/
noncomputable def Operational.unrestrictedSystem (O : Operational C R)
    (T : Finset C) : C2.Control.System O.BState (Finset R) := by
  classical
  exact {
    states := O.boundedCarrier
    safe := fun s => decide (T ⊆ O.present (Operational.BState.toState O s))
    moves := fun s => (Finset.univ.filter
      (fun F => O.Admissible (Operational.BState.toState O s) F)).toList
    post := fun s F => [Operational.BState.ofState O
      (O.step (Operational.BState.toState O s) F ∅)
      (O.step_bounded _ (Operational.BState.bounded O s) F ∅)] }

/-- Membership in the unrestricted move list is precisely admissibility. -/
theorem Operational.mem_unrestricted_moves (O : Operational C R)
    (T : Finset C) (s : O.BState) (F : Finset R) :
    F ∈ (O.unrestrictedSystem T).moves s ↔
      O.Admissible (Operational.BState.toState O s) F := by
  simp [Operational.unrestrictedSystem]

/-- Empty firing is always one of the unrestricted C2 moves. -/
theorem Operational.empty_mem_unrestricted_moves (O : Operational C R)
    (T : Finset C) (s : O.BState) : ∅ ∈ (O.unrestrictedSystem T).moves s := by
  rw [O.mem_unrestricted_moves]
  exact ⟨Finset.empty_subset _, by intro k hk; simp⟩

/-- An unrestricted adversary can extinguish any target capability of age at
most one by choosing empty firing, so such a state is outside the C2 kernel. -/
theorem Operational.unrestricted_kernel_excludes_age_one (O : Operational C R)
    (T : Finset C) (s : O.BState) (c : C) (hc : c ∈ T)
    (hage : Operational.BState.toState O s c ≤ 1) :
    C2.Control.kernel (O.unrestrictedSystem T) s = false := by
  cases hk : C2.Control.kernel (O.unrestrictedSystem T) s with
  | false => rfl
  | true =>
      have hpre := (C2.Control.C2_T3_kernel_fixed (O.unrestrictedSystem T) s).mp hk
      let next := Operational.BState.ofState O
        (O.step (Operational.BState.toState O s) ∅ ∅)
        (O.step_bounded _ (Operational.BState.bounded O s) ∅ ∅)
      have hnext : C2.Control.kernel (O.unrestrictedSystem T) next = true :=
        (hpre.2.2 ∅ (O.empty_mem_unrestricted_moves T s)).2 next (by
          simp [Operational.unrestrictedSystem, next])
      have hs := C2.Control.C2_T3_kernel_safe (O.unrestrictedSystem T) next hnext
      have hsafe : T ⊆ O.present (Operational.BState.toState O next) := by
        simpa [Operational.unrestrictedSystem] using hs
      have hp := hsafe hc
      have hz : O.step (Operational.BState.toState O s) ∅ ∅ c = 0 := by
        simp only [Operational.step, Finset.image_empty, Finset.union_empty,
          Finset.notMem_empty, ↓reduceIte]
        omega
      simp [next, Operational.BState.toState_ofState, Operational.present, hz] at hp

end SelfCarried
