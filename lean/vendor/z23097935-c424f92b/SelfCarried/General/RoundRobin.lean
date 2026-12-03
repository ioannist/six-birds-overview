import SelfCarried.General.Density
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T4.3: for a nonempty support set, this is
`⌈|S|/k⌉` when `k ≥ 1`. -/
def rrPeriod (S : Finset C) (k : Nat) : Nat := (S.card - 1) / k + 1

theorem rrPeriod_pos (S : Finset C) (k : Nat) : 0 < rrPeriod S k := by
  simp [rrPeriod]

noncomputable def rrEnum (S : Finset C) :
    {c : C // c ∈ S} ≃ Fin S.card := by
  classical
  apply Fintype.equivFinOfCardEq
  simpa using (Fintype.card_subtype (fun c : C => c ∈ S))

/-- Choose one realized supporting rule per member of `S`. -/
noncomputable def Rules.supportRule (Q : Rules C R) (S : Finset C)
    (hS : Q.RealizedSelfSupporting S) (c : {c : C // c ∈ S}) : R := by
  classical
  exact Classical.choose (Finset.mem_image.mp (hS c.property))

theorem Rules.supportRule_spec (Q : Rules C R) (S : Finset C)
    (hS : Q.RealizedSelfSupporting S) (c : {c : C // c ∈ S}) :
    Q.realizedPremises (Q.supportRule S hS c) ⊆ S ∧
    Q.output (Q.supportRule S hS c) = c.val := by
  classical
  have h := Classical.choose_spec (Finset.mem_image.mp (hS c.property))
  exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩

/-- The finite block of supporting rules assigned to one phase. -/
noncomputable def Rules.rrBlock (Q : Rules C R) (S : Finset C)
    (hS : Q.RealizedSelfSupporting S) (k : Nat)
    (i : Fin (rrPeriod S k)) : Finset R := by
  classical
  exact ((Finset.univ : Finset {c : C // c ∈ S}).filter
    (fun c => (rrEnum S c).val / k = i.val)).image (Q.supportRule S hS)

/-- Every block respects capacity `k`. -/
theorem Rules.rrBlock_card_le (Q : Rules C R) (S : Finset C)
    (hS : Q.RealizedSelfSupporting S) (k : Nat) (hk : 1 ≤ k)
    (i : Fin (rrPeriod S k)) : (Q.rrBlock S hS k i).card ≤ k := by
  classical
  let block : Finset {c : C // c ∈ S} :=
    (Finset.univ : Finset {c : C // c ∈ S}).filter
      (fun c => (rrEnum S c).val / k = i.val)
  have hblock : block.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn
      (fun c : {c : C // c ∈ S} => (rrEnum S c).val % k)
    · intro c hc
      exact Finset.mem_range.mpr (Nat.mod_lt _ hk)
    · intro a ha b hb hmod
      have hda : (rrEnum S a).val / k = i.val :=
        (Finset.mem_filter.mp ha).2
      have hdb : (rrEnum S b).val / k = i.val :=
        (Finset.mem_filter.mp hb).2
      have hval : (rrEnum S a).val = (rrEnum S b).val := by
        change (rrEnum S a).val % k = (rrEnum S b).val % k at hmod
        calc
          (rrEnum S a).val = k * ((rrEnum S a).val / k) +
              (rrEnum S a).val % k := (Nat.div_add_mod _ _).symm
          _ = k * ((rrEnum S b).val / k) +
              (rrEnum S b).val % k := by rw [hda, hdb, hmod]
          _ = (rrEnum S b).val := Nat.div_add_mod _ _
      exact (rrEnum S).injective (Fin.ext hval)
  calc
    (Q.rrBlock S hS k i).card ≤ block.card := by
      exact Finset.card_image_le
    _ ≤ (Finset.range k).card := hblock
    _ = k := by simp

/-- Each capability is assigned to a phase below `rrPeriod`. -/
theorem rrEnum_div_lt_period (S : Finset C) (k : Nat)
    (hS : S.Nonempty) (c : {c : C // c ∈ S}) :
    (rrEnum S c).val / k < rrPeriod S k := by
  have hn : 0 < S.card := Finset.card_pos.mpr hS
  have hlt := (rrEnum S c).isLt
  have hle : (rrEnum S c).val ≤ S.card - 1 := by omega
  have hdiv := Nat.div_le_div_right (c := k) hle
  dsimp [rrPeriod]
  omega

/-- Every member of `S` has its supporting rule in one block. -/
theorem Rules.rrBlock_covers (Q : Rules C R) (S : Finset C)
    (hS : Q.RealizedSelfSupporting S) (hSn : S.Nonempty)
    (k : Nat) (c : C) (hc : c ∈ S) :
    ∃ i : Fin (rrPeriod S k), ∃ r ∈ Q.rrBlock S hS k i,
      Q.output r = c ∧ Q.realizedPremises r ⊆ S := by
  classical
  let cc : {c : C // c ∈ S} := ⟨c, hc⟩
  let i : Fin (rrPeriod S k) :=
    ⟨(rrEnum S cc).val / k, rrEnum_div_lt_period S k hSn cc⟩
  refine ⟨i, Q.supportRule S hS cc, ?_, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨cc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rfl
  · exact (Q.supportRule_spec S hS cc).2
  · exact (Q.supportRule_spec S hS cc).1

/-- Every interval of `m` consecutive natural numbers contains exactly
one number congruent to a selected phase modulo `m`. -/
theorem exists_phase_in_window (m t i : Nat) (hm : 0 < m)
    (ht : m ≤ t) (hi : i < m) :
    ∃ j, t-m ≤ j ∧ j < t ∧ j % m = i := by
  let a := t-1-i
  let j := i + (a/m)*m
  have hia : i+a = t-1 := by omega
  have hdiv := Nat.div_add_mod a m
  have hmod := Nat.mod_lt a hm
  have hdiv' : (a/m)*m + a%m = a := by
    simpa [Nat.mul_comm] using hdiv
  have hrel : t-1 = j + a%m := by
    dsimp [j]
    omega
  refine ⟨j, ?_, ?_, ?_⟩
  · dsimp [j]
    omega
  · dsimp [j]
    omega
  · dsimp [j]
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mul_mod] using
      (show (i + (a/m)*m) % m = i by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hi]
        simp)

/-- State trajectory of a time-indexed policy. -/
def Operational.timeTrajectory (O : Operational C R) (B : Finset C)
    (E : Contract O) (π : Policy O) : Nat → State C
  | 0 => O.init B
  | t+1 => O.step (O.timeTrajectory B E π t)
      (π.choose t (O.timeTrajectory B E π t)) (E.input t)

/-- A time-indexed admissible policy determines a run. -/
def Operational.runOfTimePolicy (O : Operational C R) (B : Finset C)
    (E : Contract O) (π : Policy O) : Run O B E where
  states := O.timeTrajectory B E π
  fires := fun t => π.choose t (O.timeTrajectory B E π t)
  initial := rfl
  admissible := fun t => π.admissible _ _
  successor := fun t => rfl

/-- A phase in a positive-length cyclic schedule. -/
def rrPhase (m : Nat) (hm : 0 < m) (t : Nat) : Fin m :=
  ⟨t % m, Nat.mod_lt _ hm⟩

/-- Time-indexed round-robin policy: retain a supplied prefix, then fire
the assigned block of supporting rules whenever it is enabled. -/
noncomputable def Operational.rrPolicy (O : Operational C R)
    (B S : Finset C) (hS : O.rules.RealizedSelfSupporting S)
    (k : Nat) (hk : 1 ≤ k) (hcap : O.capacity = some k)
    (ρ : Run O B (Contract.empty O)) (t₁ : Nat) : Policy O := by
  classical
  let m := rrPeriod S k
  refine { choose := ?_, admissible := ?_ }
  · intro t s
    exact (if t < t₁ then ρ.fires t else
      O.rules.rrBlock S hS k (rrPhase m (rrPeriod_pos S k) (t-t₁))) ∩ O.enabled s
  · intro t s
    constructor
    · exact Finset.inter_subset_right
    · intro k' hk'
      have heq : k' = k := by
        rw [hcap] at hk'
        exact Option.some.inj hk' |>.symm
      subst k'
      by_cases ht : t < t₁
      · have hcard := (ρ.admissible t).2 k hcap
        change ((if t < t₁ then ρ.fires t else
          O.rules.rrBlock S hS k (rrPhase m (rrPeriod_pos S k) (t-t₁))) ∩
            O.enabled s).card ≤ k
        rw [if_pos ht]
        calc
          _ ≤ (ρ.fires t).card := by
            exact Finset.card_le_card (by
              intro r hr
              exact (Finset.mem_inter.mp hr).1)
          _ ≤ k := hcard
      · have hcard := O.rules.rrBlock_card_le S hS k hk
          (rrPhase m (rrPeriod_pos S k) (t-t₁))
        change ((if t < t₁ then ρ.fires t else
          O.rules.rrBlock S hS k (rrPhase m (rrPeriod_pos S k) (t-t₁))) ∩
            O.enabled s).card ≤ k
        rw [if_neg ht]
        calc
          _ ≤ (O.rules.rrBlock S hS k
              (rrPhase m (rrPeriod_pos S k) (t-t₁))).card := by
                exact Finset.card_le_card (by
                  intro r hr
                  exact (Finset.mem_inter.mp hr).1)
          _ ≤ k := hcard

/-- The constructed round-robin run agrees with its prefix through
the handoff round. -/
theorem Operational.rrRun_prefix (O : Operational C R)
    (B S : Finset C) (hS : O.rules.RealizedSelfSupporting S)
    (k : Nat) (hk : 1 ≤ k) (hcap : O.capacity = some k)
    (ρ : Run O B (Contract.empty O)) (t₁ : Nat) :
    let π := O.rrPolicy B S hS k hk hcap ρ t₁
    let τ := O.runOfTimePolicy B (Contract.empty O) π
    ∀ t, t ≤ t₁ → τ.states t = ρ.states t := by
  dsimp
  intro t
  induction t with
  | zero =>
      intro _
      exact ρ.initial.symm
  | succ t ih =>
      intro ht
      have hlt : t < t₁ := by omega
      rw [(O.runOfTimePolicy B (Contract.empty O)
        (O.rrPolicy B S hS k hk hcap ρ t₁)).successor]
      rw [ih (by omega)]
      have hchoice : (O.rrPolicy B S hS k hk hcap ρ t₁).choose t
          (ρ.states t) = ρ.fires t := by
        simp [Operational.rrPolicy, hlt,
          Finset.inter_eq_left.mpr (ρ.admissible t).1]
      have hfire : (O.runOfTimePolicy B (Contract.empty O)
          (O.rrPolicy B S hS k hk hcap ρ t₁)).fires t = ρ.fires t := by
        change (O.rrPolicy B S hS k hk hcap ρ t₁).choose t
          ((O.runOfTimePolicy B (Contract.empty O)
            (O.rrPolicy B S hS k hk hcap ρ t₁)).states t) = ρ.fires t
        rw [ih (by omega)]
        exact hchoice
      rw [hfire]
      simpa [Contract.empty] using (ρ.successor t).symm

/-- D1-T4.3: a complete supporting block schedule preserves every member
of `S` after a handoff state with a full cycle of remaining lifetime. -/
theorem Operational.roundRobin_sufficiency (O : Operational C R)
    (B S : Finset C) (hS : O.rules.RealizedSelfSupporting S)
    (hSn : S.Nonempty) (k : Nat) (hk : 1 ≤ k)
    (hcap : O.capacity = some k)
    (hlife : ∀ c ∈ S, rrPeriod S k ≤ O.lifetime c)
    (ρ : Run O B (Contract.empty O)) (t₁ : Nat)
    (hages : ∀ c ∈ S, rrPeriod S k ≤ ρ.states t₁ c) :
    ∃ τ : Run O B (Contract.empty O),
      (∀ t ≤ t₁, τ.states t = ρ.states t) ∧
      (∀ t, t₁ ≤ t → S ⊆ O.present (τ.states t)) := by
  classical
  let m := rrPeriod S k
  let π := O.rrPolicy B S hS k hk hcap ρ t₁
  let τ := O.runOfTimePolicy B (Contract.empty O) π
  have hprefix : ∀ t ≤ t₁, τ.states t = ρ.states t :=
    O.rrRun_prefix B S hS k hk hcap ρ t₁
  have hm : 0 < m := rrPeriod_pos S k
  have hsafe : ∀ n : Nat, S ⊆ O.present (τ.states (t₁+n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc
      by_cases hn : n < m
      · have hbase : m ≤ τ.states t₁ c := by
          rw [hprefix t₁ (le_refl _)]
          exact hages c hc
        have hage := τ.age_from_round t₁ n c
        have hpos : 0 < τ.states (t₁+n) c := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · have hnm : m ≤ n := by omega
        obtain ⟨i, r, hrblock, hrout, hrprem⟩ :=
          O.rules.rrBlock_covers S hS hSn k c hc
        obtain ⟨j, hjlo, hjhi, hjphase⟩ :=
          exists_phase_in_window m n i.val hm hnm i.isLt
        have hjnonneg : t₁ ≤ t₁+j := by omega
        have hpres : S ⊆ O.present (τ.states (t₁+j)) := ih j hjhi
        have hren : τ.Renewed (t₁+j) c := by
          have henabled : r ∈ O.enabled (τ.states (t₁+j)) := by
            apply Finset.mem_filter.mpr
            constructor
            · exact Finset.mem_univ _
            · exact Finset.Subset.trans hrprem hpres
          have hphase : rrPhase m hm ((t₁+j)-t₁) = i := by
            apply Fin.ext
            simpa [rrPhase] using hjphase
          have hfire : r ∈ τ.fires (t₁+j) := by
            change r ∈ π.choose (t₁+j) (τ.states (t₁+j))
            dsimp [π, Operational.rrPolicy]
            rw [if_neg (by omega : ¬t₁+j < t₁)]
            have hblock' : r ∈ O.rules.rrBlock S hS k
                (rrPhase m hm ((t₁+j)-t₁)) := by
              rw [hphase]
              exact hrblock
            exact Finset.mem_inter.mpr ⟨hblock', henabled⟩
          simp only [Run.Renewed, Contract.empty, Finset.union_empty]
          exact Finset.mem_image.mpr ⟨r, hfire, hrout⟩
        have hrenew := τ.age_since_renewal (t₁+j) (t₁+n) c hren (by omega)
        have hpos : 0 < τ.states (t₁+n) c := by
          have hL := hlife c hc
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
  refine ⟨τ, hprefix, ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hsafe n

/-- D1-T4.3, target form: the round-robin construction witnesses
self-carriage of every target inside its supporting set. -/
theorem Operational.roundRobin_selfCarried (O : Operational C R)
    (B S T : Finset C) (hTS : T ⊆ S)
    (hS : O.rules.RealizedSelfSupporting S) (hSn : S.Nonempty)
    (k : Nat) (hk : 1 ≤ k) (hcap : O.capacity = some k)
    (hlife : ∀ c ∈ S, rrPeriod S k ≤ O.lifetime c)
    (ρ : Run O B (Contract.empty O)) (t₁ : Nat)
    (hages : ∀ c ∈ S, rrPeriod S k ≤ ρ.states t₁ c) :
    O.SelfCarried B T := by
  obtain ⟨τ, _, hsafe⟩ :=
    O.roundRobin_sufficiency B S hS hSn k hk hcap hlife ρ t₁ hages
  exact ⟨τ, t₁, fun t ht => hTS.trans (hsafe t ht)⟩

end SelfCarried
