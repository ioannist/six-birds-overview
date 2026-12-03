import SelfCarried.Reachability
import TypedWhy.Horn.Closure
import Mathlib.Tactic

namespace SelfCarried

variable {C R R' : Type} [Fintype C] [Fintype R] [Fintype R']
  [DecidableEq C] [DecidableEq R] [DecidableEq R']

/-- A finite inflationary iteration reaches a plateau within the number of
elements outside its initial set. -/
theorem iterate_plateau_seed_bound (f : Finset C → Finset C)
    (hinfl : ∀ S, S ⊆ f S) (B : Finset C) :
    (f^[Fintype.card C - B.card + 1]) B =
      (f^[Fintype.card C - B.card]) B := by
  let S : Nat → Finset C := fun n => (f^[n]) B
  have hs (n : Nat) : S (n+1) = f (S n) := by simp [S, Function.iterate_succ_apply']
  have hinc (n : Nat) : S n ⊆ S (n+1) := by rw [hs]; exact hinfl _
  have hplateau (n : Nat) (h : S (n+1) = S n) : ∀ k, S (n+k) = S n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, hs, ih]; exact (hs n).symm.trans h
  have hBcard : B.card ≤ Fintype.card C := by
    simpa using Finset.card_le_univ B
  by_contra hn
  let N := Fintype.card C - B.card
  have hstrict (n : Nat) (hnle : n ≤ N) : S n ⊂ S (n+1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hinc n, ?_⟩
    intro heq
    have hp := hplateau n heq.symm (N-n)
    have hp' := hplateau n heq.symm (N+1-n)
    have e1 : n+(N-n)=N := by omega
    have e2 : n+(N+1-n)=N+1 := by omega
    exact hn (by simpa [S, N, e1, e2] using hp'.trans hp.symm)
  have hseed : ∀ n, B ⊆ S n := by
    intro n
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih => exact ih.trans (hinc n)
  have hcard : ∀ n, n ≤ N+1 → B.card+n ≤ (S n).card := by
    intro n hnle
    induction n with
    | zero => simpa [S] using Nat.le_refl B.card
    | succ n ih =>
        have hs' := Finset.card_lt_card (hstrict n (by omega))
        omega
  have htop : (S (N+1)).card ≤ Fintype.card C := by
    simpa using Finset.card_le_univ (S (N+1))
  have := hcard (N+1) (Nat.le_refl _)
  dsimp [N] at *
  omega

/-- D1-T1.2: the first declared plateau is at most `|C| - |B|`. -/
theorem Rules.h_le_card_sub_seed (Q : Rules C R) (B : Finset C) :
    Q.h B ≤ Fintype.card C - B.card := by
  have hi : ∀ n, Q.stage B n = ((fun S => S ∪ Q.G S)^[n]) B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [Rules.stage, ih, Function.iterate_succ_apply']
  have hp := iterate_plateau_seed_bound (fun S => S ∪ Q.G S)
    (fun S => Finset.subset_union_left) B
  apply Nat.find_le
  simpa only [hi] using hp

/-- D1-T1.2: the first realized plateau obeys the same bound. -/
theorem Rules.hPlus_le_card_sub_seed (Q : Rules C R) (B : Finset C) :
    Q.hPlus B ≤ Fintype.card C - B.card := by
  have hi : ∀ n, Q.stagePlus B n = ((fun S => S ∪ Q.Gplus S)^[n]) B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [Rules.stagePlus, ih, Function.iterate_succ_apply']
  have hp := iterate_plateau_seed_bound (fun S => S ∪ Q.Gplus S)
    (fun S => Finset.subset_union_left) B
  apply Nat.find_le
  simpa only [hi] using hp

/-- D1-T1.2: declared finite stages are weakly increasing. -/
theorem Rules.stage_mono_index (Q : Rules C R) (B : Finset C)
    {m n : Nat} (h : m ≤ n) : Q.stage B m ⊆ Q.stage B n := by
  intro x hx
  have hs := EffectiveReceipts.stage_mono Q.declaredP12
    (↑B : Set C) h
  rw [← Q.stage_eq_P12 B m, ← Q.stage_eq_P12 B n] at hs
  exact hs hx

/-- D1-T1.2: realized finite stages are weakly increasing. -/
theorem Rules.stagePlus_mono_index (Q : Rules C R) (B : Finset C)
    {m n : Nat} (h : m ≤ n) : Q.stagePlus B m ⊆ Q.stagePlus B n := by
  intro x hx
  have hs := EffectiveReceipts.stage_mono Q.realizedP12
    (↑B : Set C) h
  rw [← Q.stagePlus_eq_P12 B m, ← Q.stagePlus_eq_P12 B n] at hs
  exact hs hx

/-- D1-T1.2: no declared strict enlargement occurs at or beyond the
number of capabilities outside the seed. -/
theorem Rules.strict_stage_index_lt_gap (Q : Rules C R) (B : Finset C)
    (n : Nat) (hstrict : Q.stage B n ⊂ Q.stage B (n+1)) :
    n < Fintype.card C - B.card := by
  let g := Fintype.card C - B.card
  by_contra hnot
  have hgn : g ≤ n := by omega
  have hi : ∀ k, Q.stage B k = ((fun S => S ∪ Q.G S)^[k]) B := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [Rules.stage, ih, Function.iterate_succ_apply']
  have hp := iterate_plateau_seed_bound (fun S => S ∪ Q.G S)
    (fun S => Finset.subset_union_left) B
  have hplateau : Q.stage B (g+1) = Q.stage B g := by
    simpa only [g, hi] using hp
  have hp12 : EffectiveReceipts.stage Q.declaredP12 (↑B : Set C) (g+1) =
      EffectiveReceipts.stage Q.declaredP12 (↑B : Set C) g := by
    rw [← Q.stage_eq_P12 B (g+1), ← Q.stage_eq_P12 B g, hplateau]
  have hn := EffectiveReceipts.stage_plateau_final Q.declaredP12
    (↑B : Set C) g hp12 (n-g)
  have hn' := EffectiveReceipts.stage_plateau_final Q.declaredP12
    (↑B : Set C) g hp12 (n+1-g)
  have e1 : g+(n-g)=n := by omega
  have e2 : g+(n+1-g)=n+1 := by omega
  rw [e1] at hn
  rw [e2] at hn'
  have he : Q.stage B (n+1) = Q.stage B n := by
    apply Finset.coe_injective
    rw [Q.stage_eq_P12 B (n+1), Q.stage_eq_P12 B n]
    exact hn'.trans hn.symm
  exact hstrict.ne he.symm

/-- D1-T1.2, realized strict-stage bound. -/
theorem Rules.strict_stagePlus_index_lt_gap (Q : Rules C R) (B : Finset C)
    (n : Nat) (hstrict : Q.stagePlus B n ⊂ Q.stagePlus B (n+1)) :
    n < Fintype.card C - B.card := by
  let g := Fintype.card C - B.card
  by_contra hnot
  have hgn : g ≤ n := by omega
  have hi : ∀ k, Q.stagePlus B k = ((fun S => S ∪ Q.Gplus S)^[k]) B := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [Rules.stagePlus, ih, Function.iterate_succ_apply']
  have hp := iterate_plateau_seed_bound (fun S => S ∪ Q.Gplus S)
    (fun S => Finset.subset_union_left) B
  have hplateau : Q.stagePlus B (g+1) = Q.stagePlus B g := by
    simpa only [g, hi] using hp
  have hp12 : EffectiveReceipts.stage Q.realizedP12 (↑B : Set C) (g+1) =
      EffectiveReceipts.stage Q.realizedP12 (↑B : Set C) g := by
    rw [← Q.stagePlus_eq_P12 B (g+1), ← Q.stagePlus_eq_P12 B g, hplateau]
  have hn := EffectiveReceipts.stage_plateau_final Q.realizedP12
    (↑B : Set C) g hp12 (n-g)
  have hn' := EffectiveReceipts.stage_plateau_final Q.realizedP12
    (↑B : Set C) g hp12 (n+1-g)
  have e1 : g+(n-g)=n := by omega
  have e2 : g+(n+1-g)=n+1 := by omega
  rw [e1] at hn
  rw [e2] at hn'
  have he : Q.stagePlus B (n+1) = Q.stagePlus B n := by
    apply Finset.coe_injective
    rw [Q.stagePlus_eq_P12 B (n+1), Q.stagePlus_eq_P12 B n]
    exact hn'.trans hn.symm
  exact hstrict.ne he.symm

/-- The first realized plateau already equals the finite closure. -/
theorem Rules.stagePlus_at_hPlus_eq_reachPlusFinset (Q : Rules C R)
    (B : Finset C) :
    Q.stagePlus B (Q.hPlus B) = Q.reachPlusFinset B := by
  have hbound : Q.hPlus B ≤ Fintype.card C := by
    exact (Q.hPlus_le_card_sub_seed B).trans (Nat.sub_le _ _)
  have hp : Q.stagePlus B (Q.hPlus B+1) = Q.stagePlus B (Q.hPlus B) := by
    unfold Rules.hPlus
    exact Nat.find_spec (p := fun n => Q.stagePlus B (n+1) = Q.stagePlus B n)
      ⟨Fintype.card C, Q.stagePlus_at_card_plateau B⟩
  have hp12 : EffectiveReceipts.stage Q.realizedP12 (↑B : Set C)
      (Q.hPlus B+1) = EffectiveReceipts.stage Q.realizedP12
        (↑B : Set C) (Q.hPlus B) := by
    rw [← Q.stagePlus_eq_P12 B _, ← Q.stagePlus_eq_P12 B _, hp]
  have hfinal := EffectiveReceipts.stage_plateau_final Q.realizedP12
    (↑B : Set C) (Q.hPlus B) hp12 (Fintype.card C - Q.hPlus B)
  have he : Q.hPlus B + (Fintype.card C - Q.hPlus B) = Fintype.card C := by
    omega
  rw [he] at hfinal
  apply Finset.coe_injective
  change (↑(Q.stagePlus B (Q.hPlus B)) : Set C) =
    ↑(Q.stagePlus B (Fintype.card C))
  rw [Q.stagePlus_eq_P12 B _, Q.stagePlus_eq_P12 B _]
  exact hfinal.symm

/-- D1-T1.1: declared reach is the least rule-closed set containing the seed. -/
theorem Rules.reach_least (Q : Rules C R) (B : Finset C) (X : Set C)
    (hB : (↑B : Set C) ⊆ X) (hX : EffectiveReceipts.RuleClosed Q.declaredP12 X) :
    Q.Reach B ⊆ X :=
  EffectiveReceipts.closure_least Q.declaredP12 _ hB hX

/-- D1-T1.1: realized reach is the least realized-rule-closed set. -/
theorem Rules.reachPlus_least (Q : Rules C R) (B : Finset C) (X : Set C)
    (hB : (↑B : Set C) ⊆ X) (hX : EffectiveReceipts.RuleClosed Q.realizedP12 X) :
    Q.ReachPlus B ⊆ X :=
  EffectiveReceipts.closure_least Q.realizedP12 _ hB hX

/-- D1-T1.1: reach contains the seed and is rule closed. -/
theorem Rules.reach_extensive_closed (Q : Rules C R) (B : Finset C) :
    (↑B : Set C) ⊆ Q.Reach B ∧
    EffectiveReceipts.RuleClosed Q.declaredP12 (Q.Reach B) :=
  ⟨EffectiveReceipts.closure_extensive _ _, EffectiveReceipts.closure_ruleClosed _ _⟩

/-- D1-T1.1: realized reach contains the seed and is rule closed. -/
theorem Rules.reachPlus_extensive_closed (Q : Rules C R) (B : Finset C) :
    (↑B : Set C) ⊆ Q.ReachPlus B ∧
    EffectiveReceipts.RuleClosed Q.realizedP12 (Q.ReachPlus B) :=
  ⟨EffectiveReceipts.closure_extensive _ _, EffectiveReceipts.closure_ruleClosed _ _⟩

/-- D1-T1.4: monotonicity in the declared seed. -/
theorem Rules.reach_mono_seed (Q : Rules C R) {B D : Finset C} (h : B ⊆ D) :
    Q.Reach B ⊆ Q.Reach D :=
  EffectiveReceipts.closure_mono _ h

/-- D1-T1.4: monotonicity in the realized seed. -/
theorem Rules.reachPlus_mono_seed (Q : Rules C R) {B D : Finset C} (h : B ⊆ D) :
    Q.ReachPlus B ⊆ Q.ReachPlus D :=
  EffectiveReceipts.closure_mono _ h

/-- D1-T1.4: rule inclusion is stated on induced P12 relations. -/
theorem Rules.reach_mono_rules (Q : Rules C R) (H : Rules C R') (B : Finset C)
    (h : EffectiveReceipts.RulesLE Q.declaredP12 H.declaredP12) :
    Q.Reach B ⊆ H.Reach B :=
  EffectiveReceipts.closure_rules_mono h _

/-- D1-T1.4: realized rule inclusion. -/
theorem Rules.reachPlus_mono_rules (Q : Rules C R) (H : Rules C R') (B : Finset C)
    (h : EffectiveReceipts.RulesLE Q.realizedP12 H.realizedP12) :
    Q.ReachPlus B ⊆ H.ReachPlus B :=
  EffectiveReceipts.closure_rules_mono h _

/-- D1-T1.5: declared reachability is exactly finite P12 derivability. -/
theorem Rules.mem_reach_iff_derivable (Q : Rules C R) (B : Finset C) (x : C) :
    x ∈ Q.Reach B ↔ EffectiveReceipts.Derivable Q.declaredP12 (↑B : Set C) x :=
  EffectiveReceipts.mem_closure_iff_derivable _ _ _

/-- D1-T1.5: realized reachability is exactly finite P12 derivability. -/
theorem Rules.mem_reachPlus_iff_derivable (Q : Rules C R) (B : Finset C) (x : C) :
    x ∈ Q.ReachPlus B ↔ EffectiveReceipts.Derivable Q.realizedP12 (↑B : Set C) x :=
  EffectiveReceipts.mem_closure_iff_derivable _ _ _

end SelfCarried
