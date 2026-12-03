import SelfCarried.General.PaperAdditions
import SelfCarried.Witnesses.W7

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- Presence is monotone in the pointwise order on remaining lifetimes. -/
theorem Operational.present_mono_state (O : Operational C R) {s u : State C}
    (h : s ≤ u) : O.present s ⊆ O.present u := by
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_lt_of_le (Finset.mem_filter.mp hc).2 (h c)⟩

/-- A rule enabled in a smaller state remains enabled in a larger state. -/
theorem Operational.enabled_mono_state (O : Operational C R) {s u : State C}
    (h : s ≤ u) : O.enabled s ⊆ O.enabled u := by
  intro r hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((Finset.mem_filter.mp hr).2).trans (O.present_mono_state h)⟩

/-- With firing and input fixed, the operational step is state-monotone. -/
theorem Operational.step_mono_state (O : Operational C R) {s u : State C}
    (h : s ≤ u) (F : Finset R) (E : Finset C) : O.step s F E ≤ O.step u F E := by
  intro c
  have hc : s c ≤ u c := h c
  simp only [Operational.step]
  split_ifs <;> omega

/-- Enlarging the firing set increases a step from a lifetime-bounded state.
Boundedness is necessary because a firing resets to the declared lifetime. -/
theorem Operational.step_mono_fires (O : Operational C R) (s : State C)
    (hs : O.Bounded s) {F H : Finset R} (hFH : F ⊆ H) (E : Finset C) :
    O.step s F E ≤ O.step s H E := by
  intro c
  have hrenew : F.image O.rules.output ∪ E ⊆ H.image O.rules.output ∪ E :=
    Finset.union_subset_union (Finset.image_subset_image hFH) Finset.Subset.rfl
  have hc := hs c
  simp only [Operational.step]
  split_ifs with hF hH hH
  · omega
  · exact False.elim (hH (hrenew hF))
  · omega
  · omega

/-- Under unbounded capacity, the maximal-policy run dominates every admissible
run with the same seed and contract, at every round and capability. -/
theorem Run.le_maximal_run {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (hcap : O.capacity = none) (t : ℕ) :
    ρ.states t ≤ (O.runOfPolicy B E (O.maxPolicy hcap)).states t := by
  induction t with
  | zero => rw [ρ.initial]; exact le_rfl
  | succ t ih =>
      let μ := O.runOfPolicy B E (O.maxPolicy hcap)
      have hfires : ρ.fires t ⊆ μ.fires t :=
        (ρ.admissible t).1.trans (O.enabled_mono_state ih)
      rw [ρ.successor, μ.successor]
      exact (O.step_mono_state ih _ _).trans
        (O.step_mono_fires _ (μ.bounded t) hfires _)

/-- Self-carriage is equivalent to eventual perpetual safety of the maximal run. -/
theorem Operational.selfCarried_iff_maximal (O : Operational C R)
    (hcap : O.capacity = none) (B T : Finset C) :
    O.SelfCarried B T ↔ ∃ t₀, ∀ t, t₀ ≤ t → T ⊆ O.present
      ((O.runOfPolicy B (Contract.empty O) (O.maxPolicy hcap)).states t) := by
  constructor
  · rintro ⟨ρ, t₀, hs⟩
    exact ⟨t₀, fun t ht => (hs t ht).trans
      (O.present_mono_state (ρ.le_maximal_run hcap t))⟩
  · rintro ⟨t₀, hs⟩
    exact ⟨O.runOfPolicy B (Contract.empty O) (O.maxPolicy hcap), t₀, hs⟩

/-- Constant-supply sustainment is equivalent to maximal-run perpetual safety. -/
theorem Operational.sustained_iff_maximal (O : Operational C R)
    (hcap : O.capacity = none) (B T X : Finset C) (hX : X ⊆ O.exterior) :
    O.Sustained B T X hX ↔ ∃ t₀, ∀ t, t₀ ≤ t → T ⊆ O.present
      ((O.runOfPolicy B (Contract.constant O X hX) (O.maxPolicy hcap)).states t) := by
  constructor
  · rintro ⟨ρ, t₀, hs⟩
    exact ⟨t₀, fun t ht => (hs t ht).trans
      (O.present_mono_state (ρ.le_maximal_run hcap t))⟩
  · rintro ⟨t₀, hs⟩
    exact ⟨O.runOfPolicy B (Contract.constant O X hX) (O.maxPolicy hcap), t₀, hs⟩

/-- A siphon is exactly the complement of a declared-closed finite set. -/
theorem Rules.siphon_iff_compl_closed (Q : Rules C R) (X : Finset C) :
    Q.Siphon X ↔ Q.Closed Xᶜ := by
  constructor
  · intro hS c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    apply Finset.mem_compl.mpr
    intro hout
    obtain ⟨p, hp⟩ := hS r hout
    exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hr).2
      (Finset.mem_inter.mp hp).1)) (Finset.mem_inter.mp hp).2
  · intro hclosed r hr
    by_contra hnone
    have hp : Q.premises r ⊆ Xᶜ := by
      intro p hp
      apply Finset.mem_compl.mpr
      intro hx
      exact hnone ⟨p, Finset.mem_inter.mpr ⟨hp, hx⟩⟩
    have ho := hclosed (Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
    exact Finset.mem_compl.mp ho hr

/-- A realized siphon is exactly the complement of a realized-closed set. -/
theorem Rules.realizedSiphon_iff_compl_closed (Q : Rules C R) (X : Finset C) :
    Q.RealizedSiphon X ↔ Q.Gplus Xᶜ ⊆ Xᶜ := by
  constructor
  · intro hS c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    apply Finset.mem_compl.mpr
    intro hout
    obtain ⟨p, hp⟩ := hS r hout
    exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hr).2
      (Finset.mem_inter.mp hp).1)) (Finset.mem_inter.mp hp).2
  · intro hclosed r hr
    by_contra hnone
    have hp : Q.realizedPremises r ⊆ Xᶜ := by
      intro p hp
      apply Finset.mem_compl.mpr
      intro hx
      exact hnone ⟨p, Finset.mem_inter.mpr ⟨hp, hx⟩⟩
    have ho := hclosed (Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
    exact Finset.mem_compl.mp ho hr

/-- Inclusion-minimal edges: no other edge is a proper subset. -/
def T3.minimalEdges (E : Finset (Finset C)) : Finset (Finset C) :=
  E.filter (fun H => ∀ K ∈ E, ¬ K ⊂ H)

/-- Every edge in a finite family contains a minimal edge from that family. -/
theorem T3.exists_minimalEdge_subset (E : Finset (Finset C)) {H : Finset C}
    (hH : H ∈ E) : ∃ K ∈ T3.minimalEdges E, K ⊆ H := by
  obtain ⟨K, hKH, hmin⟩ := EffectiveReceipts.Support.minimal_subset
    (feasible := fun K => K ∈ E) hH
  refine ⟨K, Finset.mem_filter.mpr ⟨hmin.1, ?_⟩, hKH⟩
  intro D hD hDK
  exact hDK.ne (Finset.Subset.antisymm hDK.subset (hmin.2 D hDK.subset hD))

/-- Hitting all edges is equivalent to hitting just the inclusion-minimal edges. -/
theorem T3.hits_iff_hits_minimalEdges (E : Finset (Finset C)) (B : Finset C) :
    (∀ H ∈ E, (B ∩ H).Nonempty) ↔
      ∀ H ∈ T3.minimalEdges E, (B ∩ H).Nonempty := by
  constructor
  · intro h H hH
    exact h H (Finset.mem_filter.mp hH).1
  · intro h H hH
    obtain ⟨K, hK, hKH⟩ := T3.exists_minimalEdge_subset E hH
    obtain ⟨c, hc⟩ := h K hK
    exact ⟨c, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hc).1, hKH (Finset.mem_inter.mp hc).2⟩⟩

/-- Minimal transversals of an arbitrary finite edge family within a seed pool. -/
def T3.minimalTransversalsOf (A : Finset C) (E : Finset (Finset C)) :
    Finset (Finset C) :=
  Finset.univ.filter (fun B => B ⊆ A ∧ (∀ H ∈ E, (B ∩ H).Nonempty) ∧
    ∀ D, D ⊂ B → D ⊆ A → ¬ ∀ H ∈ E, (D ∩ H).Nonempty)

/-- Removing nonminimal edges leaves exactly the same minimal transversals. -/
theorem T3.minimalTransversalsOf_eq_minimalEdges (A : Finset C)
    (E : Finset (Finset C)) :
    T3.minimalTransversalsOf A E = T3.minimalTransversalsOf A (T3.minimalEdges E) := by
  ext B
  simp only [T3.minimalTransversalsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hBA, hhits, hmin⟩
    refine ⟨hBA, (T3.hits_iff_hits_minimalEdges E B).mp hhits, ?_⟩
    intro D hDB hDA hD
    exact hmin D hDB hDA ((T3.hits_iff_hits_minimalEdges E D).mpr hD)
  · rintro ⟨hBA, hhits, hmin⟩
    refine ⟨hBA, (T3.hits_iff_hits_minimalEdges E B).mpr hhits, ?_⟩
    intro D hDB hDA hD
    exact hmin D hDB hDA ((T3.hits_iff_hits_minimalEdges E D).mp hD)

/-- Only the minimal target-intersecting siphon edges need be hit by a seed. -/
theorem Rules.seeds_iff_minimal_edges (Q : Rules C R) (A T B : Finset C)
    (hBA : B ⊆ A) : T ⊆ Q.reachFinset B ↔
      ∀ H ∈ T3.minimalEdges (T3.siphonEdges Q A T), (B ∩ H).Nonempty :=
  (Q.seeds_iff_transversal A T B hBA).trans (T3.hits_iff_hits_minimalEdges _ B)

/-- The existing D1 minimal transversals coincide with those of its minimal edges. -/
theorem Rules.minimalTransversals_eq_minimal_edges (Q : Rules C R) (A T : Finset C) :
    T3.minimalTransversals Q A T =
      T3.minimalTransversalsOf A (T3.minimalEdges (T3.siphonEdges Q A T)) := by
  change T3.minimalTransversalsOf A (T3.siphonEdges Q A T) = _
  exact T3.minimalTransversalsOf_eq_minimalEdges A _

/-- With an empty seed, the supplied-support set is the full realized closure
of the supply. This set identity is independent of supply authorization. -/
theorem Operational.suppliedSupport_empty_eq_reachPlus (O : Operational C R)
    (X : Finset C) : O.SuppliedSupport ∅ X = O.rules.reachPlusFinset X := by
  apply Finset.Subset.antisymm
  · simpa using O.suppliedSupport_subset_reach ∅ X
  · have hs : O.rules.reachPlusFinset X ⊆
        O.rules.Gplus (O.rules.reachPlusFinset X) ∪ X := by
      simpa only [Rules.reachPlusFinset, Finset.union_comm] using
        O.rules.stagePlus_subset_seed_union_Gplus X (Fintype.card C)
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨O.rules.reachPlusFinset X,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; exact hs⟩, hc⟩

/-- Restrict a rule system to a declared finite rule subset. -/
def Rules.restrict (Q : Rules C R) (Rs : Finset R) : Rules C {r : R // r ∈ Rs} where
  premises r := Q.premises r.val
  output r := Q.output r.val
  realizer r := Q.realizer r.val

/-- Reflexively autocatalytic and food-generated: every chosen rule's declared
premises and realizer belong to the declared food closure using those rules. -/
def Rules.RAF (Q : Rules C R) (Rs : Finset R) (F : Finset C) : Prop :=
  let cl := (Q.restrict Rs).reachFinset F
  ∀ r ∈ Rs, Q.premises r ⊆ cl ∧ Q.realizer r ∈ cl

/-- A rule subset containing every rule realized-enabled at the realized food
closure has declared food closure containing the full realized closure. -/
theorem Rules.realized_reach_subset_restricted_of_enabled (Q : Rules C R)
    (Rs : Finset R) (F : Finset C)
    (hen : ∀ r, Q.realizedPremises r ⊆ Q.reachPlusFinset F → r ∈ Rs) :
    Q.reachPlusFinset F ⊆ (Q.restrict Rs).reachFinset F := by
  let Q' := Q.restrict Rs
  let cl := Q'.reachFinset F
  have hclosed : Q'.G cl ⊆ cl := by
    apply (Q'.ruleClosed_declared_iff cl).mp
    simpa only [cl, ← Q'.reachFinset_eq_Reach F] using
      (Q'.reach_extensive_closed F).2
  have hstages : ∀ n, n ≤ Fintype.card C → Q.stagePlus F n ⊆ cl := by
    intro n hn
    induction n with
    | zero =>
        intro c hc
        have h := (Q'.reach_extensive_closed F).1 hc
        rw [← Q'.reachFinset_eq_Reach F] at h
        exact h
    | succ n ih =>
        have hi := ih (by omega)
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact hi hc
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
          have hp := (Finset.mem_filter.mp hr).2
          have hrRs : r ∈ Rs := hen r
            (hp.trans (Q.stagePlus_mono_index F (by omega)))
          apply hclosed
          refine Finset.mem_image.mpr ⟨⟨r, hrRs⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact Finset.subset_union_left.trans (hp.trans hi)
  exact hstages _ le_rfl

/-- In particular the containment holds for every RAF subset satisfying the
same realized-enabled-rule coverage condition. -/
theorem Rules.realized_reach_subset_RAF_closure (Q : Rules C R)
    (Rs : Finset R) (F : Finset C) (_hRAF : Q.RAF Rs F)
    (hen : ∀ r, Q.realizedPremises r ⊆ Q.reachPlusFinset F → r ∈ Rs) :
    Q.reachPlusFinset F ⊆ (Q.restrict Rs).reachFinset F :=
  Q.realized_reach_subset_restricted_of_enabled Rs F hen

/-- At most one task is selected per day, with every task in every window of
its declared lifetime. This definition includes idle days and empty task types. -/
def PinwheelSchedulable {α : Type} (L : α → ℕ) : Prop :=
  ∃ f : ℕ → Option α, ∀ c t, ∃ s,
    t ≤ s ∧ s < t + L c ∧ f s = some c

/-- State recursion for a prescribed firing sequence, before admissibility is
proved. Every transition still follows the operational update exactly. -/
def Operational.firingTrajectory (O : Operational C R) (B : Finset C)
    (E : Contract O) (F : ℕ → Finset R) : ℕ → State C
  | 0 => O.init B
  | t + 1 => O.step (O.firingTrajectory B E F t) (F t) (E.input t)

/-- Initial seed age is a lower bound even for a prescribed firing sequence. -/
theorem Operational.firingTrajectory_seed_age (O : Operational C R)
    (B : Finset C) (E : Contract O) (F : ℕ → Finset R)
    (c : C) (hc : c ∈ B) (t : ℕ) :
    O.lifetime c - t ≤ O.firingTrajectory B E F t c := by
  induction t with
  | zero => simp [Operational.firingTrajectory, Operational.init, hc]
  | succ t ih =>
      simp only [Operational.firingTrajectory, Operational.step]
      split_ifs <;> omega

/-- Every prescribed renewal provides the usual lifetime lower bound later. -/
theorem Operational.firingTrajectory_age_since_renewal (O : Operational C R)
    (B : Finset C) (E : Contract O) (F : ℕ → Finset R)
    (j t : ℕ) (c : C) (hren : c ∈ (F j).image O.rules.output ∪ E.input j)
    (hjt : j + 1 ≤ t) :
    O.lifetime c - (t - (j + 1)) ≤ O.firingTrajectory B E F t c := by
  have hfresh : O.firingTrajectory B E F (j + 1) c = O.lifetime c := by
    simp only [Operational.firingTrajectory, Operational.step, if_pos hren]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjt
  induction n with
  | zero => simp [hfresh]
  | succ n ih =>
      rw [Nat.add_succ]
      simp only [Operational.firingTrajectory, Operational.step]
      split_ifs <;> omega

/-- Once its firing choices are proved admissible, the prescribed recursion
is an actual run of the operational system. -/
def Operational.runOfFires (O : Operational C R) (B : Finset C)
    (E : Contract O) (F : ℕ → Finset R)
    (hF : ∀ t, O.Admissible (O.firingTrajectory B E F t) (F t)) : Run O B E where
  states := O.firingTrajectory B E F
  fires := F
  initial := rfl
  admissible := hF
  successor := fun _ => rfl

/-- A safe suffix of any capacity-one self-renewing run gives a pinwheel
schedule after shifting the origin to that suffix. -/
theorem W7.pinwheel_of_selfCarried_univ (L : C → ℕ) (hL : ∀ c, 1 ≤ L c)
    (hcarry : (W7.scheduler L hL).SelfCarried Finset.univ Finset.univ) :
    PinwheelSchedulable L := by
  classical
  obtain ⟨ρ, t₀, hsafe⟩ := hcarry
  let f : ℕ → Option C := fun t =>
    if h : (ρ.fires (t₀ + t)).Nonempty then some (Classical.choose h) else none
  refine ⟨f, ?_⟩
  intro c t
  obtain ⟨j, r, hj, hjlt, hr, hrc⟩ :=
    ρ.safe_window_has_output t₀ hsafe c (Finset.mem_univ _) (t₀ + t) (by omega)
  change r = c at hrc
  subst r
  have heq : t₀ + (j - t₀) = j := by omega
  refine ⟨j - t₀, by omega, by change j < t₀ + t + L c at hjlt; omega, ?_⟩
  have hmem : c ∈ ρ.fires (t₀ + (j - t₀)) := by simpa [heq] using hr
  have hne : (ρ.fires (t₀ + (j - t₀))).Nonempty := ⟨c, hmem⟩
  have hcard : (ρ.fires (t₀ + (j - t₀))).card ≤ 1 :=
    (ρ.admissible _).2 1 rfl
  have hchosen : Classical.choose hne = c :=
    (Finset.card_le_one.mp hcard) _ (Classical.choose_spec hne) _ hmem
  simp only [f, dif_pos hne, hchosen]

/-- A pinwheel schedule defines admissible firings from full initial lifetimes,
keeping every capability present at every round, including round zero. -/
theorem W7.selfCarried_univ_of_pinwheel (L : C → ℕ) (hL : ∀ c, 1 ≤ L c)
    (hsched : PinwheelSchedulable L) :
    (W7.scheduler L hL).SelfCarried Finset.univ Finset.univ := by
  obtain ⟨f, hwindow⟩ := hsched
  let O := W7.scheduler L hL
  let F : ℕ → Finset C := fun t => (f t).toFinset
  have hpositive : ∀ t c, 0 < O.firingTrajectory Finset.univ (Contract.empty O) F t c := by
    intro t c
    by_cases ht : t < L c
    · have hage := O.firingTrajectory_seed_age Finset.univ (Contract.empty O) F
        c (Finset.mem_univ _) t
      change L c - t ≤ _ at hage
      omega
    · obtain ⟨j, hj, hjlt, hfc⟩ := hwindow c (t - L c)
      have hjt : j + 1 ≤ t := by omega
      have hren : c ∈ (F j).image O.rules.output ∪ (Contract.empty O).input j := by
        simp [F, hfc, O, W7.scheduler, W7.selfRules]
      have hage := O.firingTrajectory_age_since_renewal Finset.univ
        (Contract.empty O) F j t c hren hjt
      change L c - (t - (j + 1)) ≤ _ at hage
      omega
  have hadm : ∀ t, O.Admissible
      (O.firingTrajectory Finset.univ (Contract.empty O) F t) (F t) := by
    intro t
    constructor
    · intro c hc
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp : c ∈ O.present (O.firingTrajectory Finset.univ (Contract.empty O) F t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpositive t c⟩
      simpa [O, W7.scheduler, W7.selfRules, Rules.realizedPremises] using hp
    · intro k hk
      change some 1 = some k at hk
      have heq : 1 = k := Option.some.inj hk
      subst k
      cases hf : f t <;> simp [F, hf]
  refine ⟨O.runOfFires Finset.univ (Contract.empty O) F hadm, 0, ?_⟩
  intro t ht c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpositive t c⟩

/-- Capacity-one perpetual presence of the fully seeded self-renewing system
is exactly the standalone pinwheel window-scheduling condition. -/
theorem W7.selfCarried_univ_iff_pinwheel (L : C → ℕ) (hL : ∀ c, 1 ≤ L c) :
    (W7.scheduler L hL).SelfCarried Finset.univ Finset.univ ↔ PinwheelSchedulable L :=
  ⟨W7.pinwheel_of_selfCarried_univ L hL, W7.selfCarried_univ_of_pinwheel L hL⟩

end SelfCarried
