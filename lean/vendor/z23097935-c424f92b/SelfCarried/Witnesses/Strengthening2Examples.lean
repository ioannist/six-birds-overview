import SelfCarried.General.Strengthening2
import SelfCarried.General.Pinwheel

namespace SelfCarried.Strengthening2Examples

namespace Oscillation

inductive Cap where | a | b | c deriving DecidableEq, Fintype
inductive Rule where | ba | ab | ac | bc deriving DecidableEq, Fintype
open Cap Rule

/-- The four declared singleton-premise rules of the oscillatory carrier. -/
def Q : Rules Cap Rule where
  premises := fun | .ba => {b} | .ab => {a} | .ac => {a} | .bc => {b}
  output := fun | .ba => a | .ab => b | .ac => c | .bc => c
  realizer := fun | .ba => b | .ab => a | .ac => a | .bc => b

def O : Operational Cap Rule where
  rules := Q
  lifetime := fun _ => 1
  lifetime_pos := by decide
  capacity := none
  exterior := ∅

def seed : Finset Cap := {b}
def target : Finset Cap := {c}
def maximal : Run O seed (Contract.empty O) :=
  O.runOfPolicy seed (Contract.empty O) (O.maxPolicy rfl)
def oddState : State Cap := fun | .a => 1 | .b => 0 | .c => 1
def evenState : State Cap := fun | .a => 0 | .b => 1 | .c => 1

theorem hPlus_seed : Q.hPlus seed = 1 := by
  unfold Rules.hPlus
  apply (Nat.find_eq_iff _).2
  constructor
  · decide
  · intro n hn
    have : n = 0 := by omega
    subst n
    decide

private theorem odd_step : O.step oddState (O.enabled oddState) ∅ = evenState := by
  decide

private theorem even_step : O.step evenState (O.enabled evenState) ∅ = oddState := by
  decide

private theorem maximal_succ (t : ℕ) : maximal.states (t + 1) =
    O.step (maximal.states t) (O.enabled (maximal.states t)) ∅ := rfl

/-- Both state profiles are computed for every cycle of the actual maximal run. -/
theorem maximal_cycle_states (n : ℕ) :
    maximal.states (2 * n + 1) = oddState ∧
      maximal.states (2 * n + 2) = evenState := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    have ho : maximal.states (2 * (n + 1) + 1) = oddState := by
      have heq : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
      rw [heq, maximal_succ, ih.2]
      exact even_step
    refine ⟨ho, ?_⟩
    have heq : 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 := by omega
    rw [heq, maximal_succ, ho]
    exact odd_step

/-- Exact pattern, including the initial singleton before the permanent cycle. -/
theorem maximal_present_pattern (t : ℕ) : O.present (maximal.states t) =
    if t = 0 then {b} else if t % 2 = 1 then {a, c} else {b, c} := by
  by_cases ht : t = 0
  · subst t
    decide
  · rw [if_neg ht]
    by_cases hm : t % 2 = 1
    · rw [if_pos hm]
      have heq : t = 2 * (t / 2) + 1 := by omega
      rw [heq, (maximal_cycle_states (t / 2)).1]
      decide
    · rw [if_neg hm]
      have heq : t = 2 * (t / 2 - 1) + 2 := by omega
      rw [heq, (maximal_cycle_states (t / 2 - 1)).2]
      decide

/-- Oscillation carries the target from round one onward, despite the seed
being below the sufficient `hPlus + 1` lifetime bound. -/
theorem oscillation_self_carried_below_seed_bound :
    Q.hPlus seed = 1 ∧ O.SelfCarried seed target ∧
      O.lifetime b < Q.hPlus seed + 1 := by
  refine ⟨hPlus_seed, ?_, ?_⟩
  · apply (O.selfCarried_iff_maximal rfl seed target).mpr
    refine ⟨1, ?_⟩
    intro t ht
    change target ⊆ O.present (maximal.states t)
    rw [maximal_present_pattern, if_neg (by omega)]
    split_ifs <;> decide
  · rw [hPlus_seed]
    decide

private theorem supporting_target_needs_both (S : Finset Cap) :
    Q.RealizedSelfSupporting S → c ∈ S → a ∈ S ∧ b ∈ S := by
  change (S ⊆ Q.Gplus S) → c ∈ S → a ∈ S ∧ b ∈ S
  fin_cases S <;> decide

/-- At every round, no realized-self-supporting set containing the target is
contained in the maximal run's present set. -/
theorem no_present_supporting_target (t : ℕ) (S : Finset Cap)
    (hS : Q.RealizedSelfSupporting S) (hc : c ∈ S) :
    ¬ S ⊆ O.present (maximal.states t) := by
  obtain ⟨ha, hb⟩ := supporting_target_needs_both S hS hc
  intro hsub
  have ha' := hsub ha
  have hb' := hsub hb
  rw [maximal_present_pattern] at ha' hb'
  split_ifs at ha' hb' <;> simp_all

end Oscillation

namespace Cycle

/-- Successor around the cycle of `h + 1` capabilities. -/
def next (h : ℕ) (i : Fin (h + 1)) : Fin (h + 1) :=
  if hi : i.val < h then ⟨i.val + 1, by omega⟩ else 0

/-- Every rule has no declared premises and is realized by its predecessor. -/
def Q (h : ℕ) : Rules (Fin (h + 1)) (Fin (h + 1)) where
  premises := fun _ => ∅
  output := next h
  realizer := id

def seed (h : ℕ) : Finset (Fin (h + 1)) := {0}

def O (h m : ℕ) (hm : 1 ≤ m) : Operational (Fin (h + 1)) (Fin (h + 1)) where
  rules := Q h
  lifetime := fun i => if i = 0 then m else 1
  lifetime_pos := by intro i; split_ifs <;> omega
  capacity := none
  exterior := ∅

def maximal (h m : ℕ) (hm : 1 ≤ m) :
    Run (O h m hm) (seed h) (Contract.empty (O h m hm)) :=
  (O h m hm).runOfPolicy (seed h) (Contract.empty (O h m hm))
    ((O h m hm).maxPolicy rfl)

theorem Gplus_eq_image (h : ℕ) (S : Finset (Fin (h + 1))) :
    (Q h).Gplus S = S.image (next h) := by
  ext i
  simp [Rules.Gplus, Rules.realizedPremises, Q]

/-- Up to depth `h`, realized closure adds exactly one new cycle position. -/
theorem stagePlus_prefix (h n : ℕ) (hn : n ≤ h) :
    (Q h).stagePlus (seed h) n = Finset.univ.filter (fun i => i.val ≤ n) := by
  induction n with
  | zero =>
    ext i
    simp only [Rules.stagePlus, seed, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hi; subst i; simp
    · intro hi; apply Fin.ext; simp only [Fin.val_zero]; omega
  | succ n ih =>
    rw [Rules.stagePlus, ih (by omega), Gplus_eq_image]
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hi | ⟨j, hj, hji⟩)
      · omega
      · have hjh : j.val < h := by omega
        rw [← hji]
        simp only [next, dif_pos hjh]
        omega
    · intro hi
      by_cases hin : i.val ≤ n
      · exact Or.inl hin
      · have hval : i.val = n + 1 := by omega
        let j : Fin (h + 1) := ⟨n, by omega⟩
        refine Or.inr ⟨j, by simp [j], ?_⟩
        apply Fin.ext
        simp [next, j, show n < h by omega, hval]

theorem stagePlus_depth_univ (h : ℕ) :
    (Q h).stagePlus (seed h) h = Finset.univ := by
  rw [stagePlus_prefix h h le_rfl]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

/-- The specified cycle really does attain every realized closure depth. -/
theorem hPlus_seed (h : ℕ) : (Q h).hPlus (seed h) = h := by
  unfold Rules.hPlus
  apply (Nat.find_eq_iff _).2
  constructor
  · rw [Rules.stagePlus, stagePlus_depth_univ]
    simp
  · intro n hn heq
    let i : Fin (h + 1) := ⟨n + 1, by omega⟩
    have hin : i ∈ (Q h).stagePlus (seed h) (n + 1) := by
      rw [stagePlus_prefix h (n + 1) (by omega)]
      simp [i]
    rw [heq, stagePlus_prefix h n (by omega)] at hin
    simp [i] at hin

theorem next_surjective (h : ℕ) : Function.Surjective (next h) := by
  intro i
  by_cases hi : i = 0
  · subst i
    refine ⟨⟨h, by omega⟩, ?_⟩
    simp [next]
  · have hp : 0 < i.val := by
      by_contra hn
      apply hi
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [next, dif_pos (show i.val - 1 < h by omega)]
    omega

theorem univ_realized_self_supporting (h : ℕ) :
    (Q h).RealizedSelfSupporting Finset.univ := by
  intro i _
  rw [Gplus_eq_image]
  obtain ⟨j, hj⟩ := next_surjective h i
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩

/-- The catalog's sufficient seed bound works at every depth in this cycle. -/
theorem seed_lifetime_depth_succ_carried (h : ℕ) :
    (O h (h + 1) (by omega)).SelfCarried (seed h) Finset.univ := by
  apply (O h (h + 1) (by omega)).sstar_implies_selfCarried rfl
  · intro i hi
    have hi0 : i = 0 := by simpa [seed] using hi
    subst i
    simp [O, hPlus_seed]
  · have hreach : (Q h).reachPlusFinset (seed h) = Finset.univ := by
      rw [← (Q h).stagePlus_at_hPlus_eq_reachPlusFinset (seed h), hPlus_seed,
        stagePlus_depth_univ]
    intro i hi
    apply Finset.mem_biUnion.mpr
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    refine ⟨?_, univ_realized_self_supporting h⟩
    change Finset.univ ⊆ (Q h).reachPlusFinset (seed h)
    rw [hreach]

def twoSteady : State (Fin 3) := fun i => if i = 0 then 2 else 1

private theorem two_maximal_succ (t : ℕ) : (maximal 2 2 (by decide)).states (t + 1) =
    (O 2 2 (by decide)).step ((maximal 2 2 (by decide)).states t)
      ((O 2 2 (by decide)).enabled ((maximal 2 2 (by decide)).states t)) ∅ := rfl

set_option maxRecDepth 10000 in
theorem depth_two_round_five :
    (maximal 2 2 (by decide)).states 5 = (fun _ => 1) := by decide

set_option maxRecDepth 10000 in
theorem depth_two_round_six :
    (maximal 2 2 (by decide)).states 6 = twoSteady := by decide

private theorem two_steady_step : (O 2 2 (by decide)).step twoSteady
    ((O 2 2 (by decide)).enabled twoSteady) ∅ = twoSteady := by decide

theorem depth_two_steady_forever (n : ℕ) :
    (maximal 2 2 (by decide)).states (6 + n) = twoSteady := by
  induction n with
  | zero => exact depth_two_round_six
  | succ n ih =>
    change (maximal 2 2 (by decide)).states ((6 + n) + 1) = twoSteady
    rw [two_maximal_succ, ih]
    exact two_steady_step

/-- Counterexample to the requested lower-lifetime failure: at depth two,
seed lifetime two carries the entire cycle permanently from round five. -/
theorem depth_two_seed_lifetime_depth_is_carried :
    (Q 2).hPlus (seed 2) = 2 ∧
      (O 2 2 (by decide)).SelfCarried (seed 2) Finset.univ := by
  refine ⟨hPlus_seed 2, ?_⟩
  apply ((O 2 2 (by decide)).selfCarried_iff_maximal rfl (seed 2) Finset.univ).mpr
  refine ⟨5, ?_⟩
  intro t ht
  change Finset.univ ⊆ (O 2 2 (by decide)).present ((maximal 2 2 (by decide)).states t)
  by_cases ht5 : t = 5
  · subst t
    rw [depth_two_round_five]
    decide
  · have heq : t = 6 + (t - 6) := by omega
    rw [heq, depth_two_steady_forever]
    decide

/-- The universal negative assertion in strengthening item 2 is false for the
specified cycle family; this refutation preserves that family's exact rules. -/
theorem not_every_depth_fails_at_seed_lifetime_depth :
    ¬ (∀ h : ℕ, ∀ hh : 1 ≤ h,
      ¬ (O h h hh).SelfCarried (seed h) Finset.univ) := by
  intro h
  exact h 2 (by decide) depth_two_seed_lifetime_depth_is_carried.2

end Cycle

/-- Every density strictly above `5/6` contains an unschedulable three-task
self-renewing system. The parameter `M` has no upper bound. -/
theorem pinwheel_optimal_density_threshold (δ : ℚ) (hδ : (5 : ℚ) / 6 < δ) :
    ∃ M : ℕ, ∃ hM : 1 ≤ M,
      (1 : ℚ) / 2 + 1 / 3 + 1 / M < δ ∧
      ¬ (W7.scheduler (W7.Three.L23M M) (W7.Three.h23M M hM)).SelfCarried
        Finset.univ Finset.univ := by
  obtain ⟨M, hM, hd⟩ := exists_pinwheel_density_below δ hδ
  refine ⟨M, hM, hd, ?_⟩
  have htarget : W7.Three.target = Finset.univ := by decide
  simpa only [htarget] using W7.Three.W7_pinwheel_all_M M hM

end SelfCarried.Strengthening2Examples
