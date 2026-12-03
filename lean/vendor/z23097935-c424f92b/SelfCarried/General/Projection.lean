import SelfCarried.General.HornAdapter
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- Lemma A′: an initial capability retains at least its unrenewed seed age. -/
theorem Run.seed_age {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (b : C) (hb : b ∈ B) (t : Nat) :
    O.lifetime b - t ≤ ρ.states t b := by
  induction t with
  | zero => simpa [ρ.initial, Operational.init, hb]
  | succ t ih =>
      rw [ρ.successor]
      simp only [Operational.step]
      split_ifs <;> omega

/-- Remaining lifetime can fall by at most one per round, starting from
any round of an arbitrary-contract run. -/
theorem Run.age_from_round {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (u n : Nat) (c : C) :
    ρ.states u c - n ≤ ρ.states (u+n) c := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : ρ.states (u + (n+1)) =
          O.step (ρ.states (u+n)) (ρ.fires (u+n)) (E.input (u+n)) := by
        simpa only [Nat.add_succ] using ρ.successor (u+n)
      rw [hstep]
      simp only [Operational.step]
      split_ifs
      · have hbound := ρ.bounded u c
        omega
      · omega


/-- Lemma A: every state of every run is lifetime bounded. -/
theorem Run.lifetime_bound {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (t : Nat) (c : C) :
    ρ.states t c ≤ O.lifetime c :=
  ρ.bounded t c

/-- A capability is renewed at transition `j` when it is produced or supplied. -/
def Run.Renewed {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (j : Nat) (c : C) : Prop :=
  c ∈ (ρ.fires j).image O.rules.output ∪ E.input j

/-- A renewal at transition `j` gives a fresh lower age bound at every
later round, regardless of subsequent renewals. -/
theorem Run.age_since_renewal {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (j t : Nat) (c : C)
    (hren : ρ.Renewed j c) (hjt : j+1 ≤ t) :
    O.lifetime c - (t-(j+1)) ≤ ρ.states t c := by
  have hfresh : ρ.states (j+1) c = O.lifetime c := by
    rw [ρ.successor]
    simp only [Operational.step]
    exact if_pos hren
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjt
  induction n with
  | zero => simpa [hfresh]
  | succ n ih =>
      rw [Nat.add_succ, ρ.successor]
      simp only [Operational.step]
      split_ifs <;> omega

/-- Lemma B: without a renewal in `[u,t)`, the lifetime at `t` is the
lifetime at `u` minus the elapsed number of rounds. -/
theorem Run.age_without_renewal {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (u n : Nat) (c : C)
    (hno : ∀ j, u ≤ j → j < u+n → ¬ρ.Renewed j c) :
    ρ.states (u+n) c = ρ.states u c - n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hno' : ∀ j, u ≤ j → j < u+n → ¬ρ.Renewed j c := by
        intro j hj hlt
        exact hno j hj (by omega)
      have hlast := hno (u+n) (by omega) (by omega)
      rw [Nat.add_succ, ρ.successor]
      simp only [Operational.step]
      simp only [Run.Renewed] at hlast
      simp only [hlast, ↓reduceIte]
      rw [ih hno']
      omega

/-- Lemma B, bounded-window form: a present capability at least `L c`
rounds after `u` has a production or supply event in `[u,t)`. -/
theorem Run.recent_explanation {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (u t : Nat) (c : C)
    (hut : u + O.lifetime c ≤ t)
    (hpresent : c ∈ O.present (ρ.states t)) :
    ∃ j, u ≤ j ∧ j < t ∧ ρ.Renewed j c := by
  by_contra hn
  have hno : ∀ j, u ≤ j → j < t → ¬ρ.Renewed j c := by
    intro j huj hjt hren
    exact hn ⟨j, huj, hjt, hren⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : u ≤ t)
  have hage := ρ.age_without_renewal u n c hno
  have hbound := ρ.lifetime_bound u c
  have hpos : 0 < ρ.states (u+n) c := (Finset.mem_filter.mp hpresent).2
  omega

/-- Lemma B in its last-event form. `u` is round zero or the last round
at which `c` was renewed. The current age is its age at `u` minus the
elapsed time, and a present capability is less than one lifetime old. -/
theorem Run.last_explanation {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (t : Nat) (c : C)
    (hp : c ∈ O.present (ρ.states t)) :
    ∃ u, u ≤ t ∧
      (u = 0 ∨ ∃ j, u = j+1 ∧ ρ.Renewed j c) ∧
      (∀ j, u ≤ j → j < t → ¬ρ.Renewed j c) ∧
      ρ.states t c = ρ.states u c - (t-u) ∧
      t-u < O.lifetime c := by
  induction t with
  | zero =>
      refine ⟨0, le_refl _, Or.inl rfl, ?_, ?_, ?_⟩
      · intro j _ hj
        omega
      · simp
      · have hpos := (Finset.mem_filter.mp hp).2
        have hbound := ρ.lifetime_bound 0 c
        omega
  | succ t ih =>
      by_cases hren : ρ.Renewed t c
      · refine ⟨t+1, le_refl _, Or.inr ⟨t, rfl, hren⟩, ?_, ?_, ?_⟩
        · intro j hlow hj
          omega
        · rw [ρ.successor]
          simp only [Operational.step]
          simp only [Run.Renewed] at hren
          simp only [if_pos hren]
          simp
        · have hL := O.lifetime_pos c
          omega
      · have hprev : c ∈ O.present (ρ.states t) := by
          have hpositive : 0 < ρ.states (t+1) c :=
            (Finset.mem_filter.mp hp).2
          rw [ρ.successor] at hpositive
          simp only [Operational.step] at hpositive
          simp only [Run.Renewed] at hren
          simp only [if_neg hren] at hpositive
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        obtain ⟨u, hut, hor, hnone, hage, _⟩ := ih hprev
        refine ⟨u, by omega, hor, ?_, ?_, ?_⟩
        · intro j huj hjt
          by_cases h : j < t
          · exact hnone j huj h
          · have : j = t := by omega
            subst j
            exact hren
        · rw [ρ.successor]
          simp only [Operational.step]
          simp only [Run.Renewed] at hren
          simp only [if_neg hren]
          rw [hage]
          omega
        · have hbound := ρ.lifetime_bound u c
          have hpositive : 0 < ρ.states (t+1) c :=
            (Finset.mem_filter.mp hp).2
          rw [ρ.successor] at hpositive
          simp only [Operational.step] at hpositive
          simp only [Run.Renewed] at hren
          simp only [if_neg hren, hage] at hpositive
          omega

/-- D1-T0.1: every logged firing has its realized premises present at
the preceding round. -/
theorem Run.firing_event_justified {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (t : Nat) (e : FiringEvent O)
    (he : e ∈ ρ.firingEvents t) :
    e.time = t+1 ∧ e.realizedPremises ⊆ O.present (ρ.states t) := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
  exact ⟨rfl, (Finset.mem_filter.mp ((ρ.admissible t).1 hr)).2⟩

/-- D1-T0.1: a newly present capability is produced or supplied in
that transition. -/
theorem Run.new_presence_explained {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (t : Nat) (c : C)
    (hnew : c ∈ O.present (ρ.states (t+1)) \ O.present (ρ.states t)) :
    ρ.Renewed t c := by
  obtain ⟨hnext, hprev⟩ := Finset.mem_sdiff.mp hnew
  have hzero : ρ.states t c = 0 := by
    have hnot : ¬ 0 < ρ.states t c := by
      intro hp
      exact hprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    omega
  rw [ρ.successor] at hnext
  by_contra hn
  have hs : O.step (ρ.states t) (ρ.fires t) (E.input t) c = 0 := by
    change ¬ c ∈ (ρ.fires t).image O.rules.output ∪ E.input t at hn
    simp [Operational.step, hn, hzero]
  have hpositive : 0 < O.step (ρ.states t) (ρ.fires t) (E.input t) c :=
    (Finset.mem_filter.mp hnext).2
  omega

/-- D1-T0.2: all presence in an arbitrary contract is justified by
realized reachability from the seed and the contract's allowed supply. -/
theorem Run.soundness {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (Xext : Finset C)
    (hE : ∀ t, E.input t ⊆ Xext) (t : Nat) :
    (↑(O.present (ρ.states t)) : Set C) ⊆ O.rules.ReachPlus (B ∪ Xext) := by
  induction t with
  | zero =>
      intro c hc
      rw [ρ.initial] at hc
      have hcB : c ∈ B := by
        simp only [Operational.present, Finset.mem_filter, Finset.mem_univ,
          true_and, Operational.init] at hc
        by_contra h
        simp [h] at hc
      exact (O.rules.reachPlus_extensive_closed (B ∪ Xext)).1
        (Finset.mem_union.mpr (Or.inl hcB))
  | succ t ih =>
      intro c hc
      by_cases hprev : c ∈ O.present (ρ.states t)
      · exact ih hprev
      have hren := ρ.new_presence_explained t c
        (Finset.mem_sdiff.mpr ⟨hc, hprev⟩)
      rcases Finset.mem_union.mp hren with hfire | hsupply
      · obtain ⟨r, hr, ho⟩ := Finset.mem_image.mp hfire
        have hp : ∀ a ∈ O.rules.realizedPremises r,
            a ∈ O.rules.ReachPlus (B ∪ Xext) := by
          intro a ha
          exact ih ((Finset.mem_filter.mp ((ρ.admissible t).1 hr)).2 ha)
        have hclosed := (O.rules.reachPlus_extensive_closed (B ∪ Xext)).2
        exact hclosed (O.rules.realizedPremises r) c ⟨r, rfl, ho⟩ hp
      · exact (O.rules.reachPlus_extensive_closed (B ∪ Xext)).1
          (Finset.mem_union.mpr (Or.inr (hE t hsupply)))

/-- D1-T0.2: the empty contract needs only the original seed. -/
theorem Run.soundness_empty {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) (t : Nat) :
    (↑(O.present (ρ.states t)) : Set C) ⊆ O.rules.ReachPlus B := by
  simpa only [Finset.union_empty] using
    (ρ.soundness ∅ (by intro t; simp [Contract.empty]) t)

/-- D1-T0.3: capabilities present at arbitrarily late rounds. -/
noncomputable def Run.Rec {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) : Finset C := by
  classical
  exact Finset.univ.filter (fun c => ∀ N, ∃ t, N ≤ t ∧ c ∈ O.present (ρ.states t))

theorem Run.mem_Rec_iff {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (c : C) :
    c ∈ ρ.Rec ↔ ∀ N, ∃ t, N ≤ t ∧ c ∈ O.present (ρ.states t) := by
  classical
  simp [Run.Rec]

/-- Recurrent presence requires arbitrarily late renewal events. -/
theorem Run.recurrent_renewals {O : Operational C R} {B : Finset C}
    {E : Contract O} (ρ : Run O B E) (c : C) (hc : c ∈ ρ.Rec) :
    ∀ N, ∃ j, N ≤ j ∧ ρ.Renewed j c := by
  intro N
  obtain ⟨t, ht, hp⟩ := (ρ.mem_Rec_iff c).mp hc (N + O.lifetime c)
  obtain ⟨j, hNj, _, hren⟩ := ρ.recent_explanation N t c ht hp
  exact ⟨j, hNj, hren⟩

/-- A finite set of rule labels cannot collectively fire arbitrarily late
for one output unless one label does so individually. -/
theorem frequently_one_rule_of_finite (fires : Nat → Finset R)
    (out : R → C) (c : C)
    (h : ∀ N, ∃ j, N ≤ j ∧ ∃ r ∈ fires j, out r = c) :
    ∃ r, ∀ N, ∃ j, N ≤ j ∧ r ∈ fires j ∧ out r = c := by
  classical
  by_contra hn
  have hr (r : R) : ∃ N, ∀ j, N ≤ j → ¬(r ∈ fires j ∧ out r = c) := by
    have hn' : ¬∀ N, ∃ j, N ≤ j ∧ r ∈ fires j ∧ out r = c := by
      intro hfreq
      exact hn ⟨r, hfreq⟩
    push_neg at hn'
    obtain ⟨N, hN⟩ := hn'
    exact ⟨N, by intro j hj hfire; exact hN j hj hfire.1 hfire.2⟩
  let cutoff (r : R) := Classical.choose (hr r)
  let M := (Finset.univ : Finset R).sup cutoff
  obtain ⟨j, hMj, r, hfire, hout⟩ := h M
  have hcut : cutoff r ≤ M :=
    Finset.le_sup (f := cutoff) (Finset.mem_univ r)
  exact (Classical.choose_spec (hr r)) j (hcut.trans hMj) ⟨hfire, hout⟩

/-- A rule firing arbitrarily late has all realized premises recurrent. -/
theorem Run.premises_recurrent_of_frequent_firing
    {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (r : R)
    (hfire : ∀ N, ∃ j, N ≤ j ∧ r ∈ ρ.fires j) :
    O.rules.realizedPremises r ⊆ ρ.Rec := by
  intro c hc
  apply (ρ.mem_Rec_iff c).mpr
  intro N
  obtain ⟨j, hj, hr⟩ := hfire N
  exact ⟨j, hj, (Finset.mem_filter.mp ((ρ.admissible j).1 hr)).2 hc⟩

/-- D1-T0.3: unsubsized recurrent capabilities support themselves by
realized rules. -/
theorem Run.rec_selfSupporting {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) :
    O.rules.RealizedSelfSupporting ρ.Rec := by
  intro c hc
  have hrenew := ρ.recurrent_renewals c hc
  have hfire : ∀ N, ∃ j, N ≤ j ∧
      ∃ r ∈ ρ.fires j, O.rules.output r = c := by
    intro N
    obtain ⟨j, hj, hren⟩ := hrenew N
    have hout : c ∈ (ρ.fires j).image O.rules.output := by
      rcases Finset.mem_union.mp hren with hp | he
      · exact hp
      · simpa [Contract.empty] using he
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.mp hout
    exact ⟨j, hj, r, hr, hrc⟩
  obtain ⟨r, hfreq⟩ := frequently_one_rule_of_finite
    ρ.fires O.rules.output c hfire
  obtain ⟨j, _, hr, hout⟩ := hfreq 0
  apply Finset.mem_image.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hout⟩
  exact ρ.premises_recurrent_of_frequent_firing r
    (by intro N; obtain ⟨j, hj, hr, _⟩ := hfreq N; exact ⟨j, hj, hr⟩)

/-- D1-T0.3: unsubsized recurrent presence is seed-reachable. -/
theorem Run.rec_subset_reachPlus {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) :
    (↑ρ.Rec : Set C) ⊆ O.rules.ReachPlus B := by
  intro c hc
  obtain ⟨t, _, hp⟩ := (ρ.mem_Rec_iff c).mp hc 0
  exact ρ.soundness_empty t hp

/-- D1-T0.3, combined recurrence certificate. -/
theorem Run.recurrent_support {O : Operational C R} {B : Finset C}
    (ρ : Run O B (Contract.empty O)) :
    O.rules.RealizedSelfSupporting ρ.Rec ∧
    (↑ρ.Rec : Set C) ⊆ O.rules.ReachPlus B :=
  ⟨ρ.rec_selfSupporting, ρ.rec_subset_reachPlus⟩

/-- Under constant supply, recurrent capabilities outside `X` require a
recurrently firing realized rule; supplied capabilities are recurrent. -/
theorem Run.rec_supplied_support {O : Operational C R} {B X : Finset C}
    {hX : X ⊆ O.exterior}
    (ρ : Run O B (Contract.constant O X hX)) :
    ρ.Rec ⊆ O.rules.Gplus ρ.Rec ∪ X := by
  intro c hc
  by_cases hcX : c ∈ X
  · exact Finset.mem_union.mpr (Or.inr hcX)
  have hrenew := ρ.recurrent_renewals c hc
  have hfire : ∀ N, ∃ j, N ≤ j ∧
      ∃ r ∈ ρ.fires j, O.rules.output r = c := by
    intro N
    obtain ⟨j, hj, hren⟩ := hrenew N
    have hout : c ∈ (ρ.fires j).image O.rules.output := by
      rcases Finset.mem_union.mp hren with hp | he
      · exact hp
      · exact False.elim (hcX (by simpa [Contract.constant] using he))
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.mp hout
    exact ⟨j, hj, r, hr, hrc⟩
  obtain ⟨r, hfreq⟩ := frequently_one_rule_of_finite
    ρ.fires O.rules.output c hfire
  obtain ⟨_, _, _, hout⟩ := hfreq 0
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_image.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hout⟩
  exact ρ.premises_recurrent_of_frequent_firing r
    (by intro N; obtain ⟨j, hj, hr, _⟩ := hfreq N; exact ⟨j, hj, hr⟩)

/-- Under constant supply, recurrent presence lies in closure from
the seed plus the supplied set. -/
theorem Run.rec_subset_supplied_reach {O : Operational C R} {B X : Finset C}
    {hX : X ⊆ O.exterior}
    (ρ : Run O B (Contract.constant O X hX)) :
    (↑ρ.Rec : Set C) ⊆ O.rules.ReachPlus (B ∪ X) := by
  intro c hc
  obtain ⟨t, _, hp⟩ := (ρ.mem_Rec_iff c).mp hc 0
  exact ρ.soundness X (by intro t; exact Finset.Subset.rfl) t hp

theorem Run.constant_supply_recurrent {O : Operational C R} {B X : Finset C}
    {hX : X ⊆ O.exterior}
    (ρ : Run O B (Contract.constant O X hX)) : X ⊆ ρ.Rec := by
  intro c hc
  apply (ρ.mem_Rec_iff c).mpr
  intro N
  refine ⟨N+1, by omega, ?_⟩
  rw [ρ.successor]
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ _
  · simpa [Operational.step, Contract.constant, hc] using O.lifetime_pos c

end SelfCarried
