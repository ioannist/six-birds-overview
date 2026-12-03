import SelfCarried.Null

namespace SelfCarried.W1

inductive Cap where | a | b deriving DecidableEq, Fintype
inductive Rule where | ab | ba deriving DecidableEq, Fintype
open Cap Rule

def Q : Rules Cap Rule where
  premises := fun | .ab => {a} | .ba => {b}
  output := fun | .ab => b | .ba => a
  realizer := fun | .ab => a | .ba => b

def both : Finset Cap := {a, b}
def seedA : Finset Cap := {a}
def seedB : Finset Cap := {b}

theorem W1_declared_sup : Q.Sup = both := by decide
theorem W1_realized_sup : Q.SupPlus = both := by decide
theorem W1_unseeded_reach : Q.reachFinset ∅ = ∅ := by decide
theorem W1_singleton_seeds_reach :
    Q.reachFinset seedA = both ∧ Q.reachFinset seedB = both := by decide

def O1 : Operational Cap Rule where
  rules := Q
  lifetime := fun _ => 1
  lifetime_pos := by decide
  capacity := none
  exterior := ∅

def stateA : State Cap := fun | .a => 1 | .b => 0
def stateB : State Cap := fun | .a => 0 | .b => 1
def state0 : State Cap := fun _ => 0
def trap : Set (State Cap) :=
  {s | (s a = 1 ∧ s b = 0) ∨ (s a = 0 ∧ s b = 1) ∨ (s a = 0 ∧ s b = 0)}
def rank (s : State Cap) : Nat := s a

theorem trap_init : O1.init seedA ∈ trap := by
  simp [trap, O1, Operational.init, seedA]
theorem trap_closed : ∀ s, s ∈ trap → ∀ F, O1.Admissible s F →
    O1.step s F ∅ ∈ trap := by
  intro s hs F hF
  unfold trap at hs ⊢
  rcases hs with h | h | h
  all_goals rcases h with ⟨ha, hb⟩
  all_goals fin_cases F <;> simp_all [O1, Operational.step, Operational.Admissible,
    Operational.enabled, Operational.present, Q, Rules.realizedPremises,
    Finset.subset_iff]

theorem rank_decreases (T : Finset Cap) (hT : a ∈ T) :
    ∀ s, s ∈ trap → T ⊆ O1.present s → ∀ F, O1.Admissible s F →
      rank (O1.step s F ∅) < rank s := by
  intro s hs hsafe F hF
  unfold trap at hs
  rcases hs with h | h | h
  · rcases h with ⟨ha, hb⟩
    fin_cases F <;> simp_all [O1, rank, Operational.step, Operational.Admissible,
      Operational.enabled, Operational.present, Q, Rules.realizedPremises,
      Finset.subset_iff]
  · have ha := hsafe hT
    rcases h with ⟨h, _⟩
    simp [Operational.present, h] at ha
  · have ha := hsafe hT
    rcases h with ⟨h, _⟩
    simp [Operational.present, h] at ha

theorem W1_target_a_not_self_carried : ¬ O1.SelfCarried seedA seedA :=
  O1.negative_trap_rank seedA seedA trap rank trap_init trap_closed
    (rank_decreases seedA (by decide))

theorem W1_both_not_self_carried : ¬ O1.SelfCarried seedA both :=
  O1.negative_trap_rank seedA both trap rank trap_init trap_closed
    (rank_decreases both (by decide))

def O2 : Operational Cap Rule where
  rules := Q
  lifetime := fun _ => 2
  lifetime_pos := by decide
  capacity := none
  exterior := ∅

def maximal : PositionalPolicy O2 where
  choose := O2.enabled
  admissible := by
    intro s
    constructor
    · exact Finset.Subset.rfl
    · intro k h
      cases h

def state12 : State Cap := fun | .a => 1 | .b => 2
def state22 : State Cap := fun _ => 2
def invariant : Set (State Cap) :=
  {s | (s a = 1 ∧ s b = 2) ∨ (s a = 2 ∧ s b = 2)}

theorem invariant_start : O2.trajectory seedA (Contract.empty O2) maximal 1 ∈ invariant := by
  change (O2.trajectory seedA (Contract.empty O2) maximal 1) a = 1 ∧
    (O2.trajectory seedA (Contract.empty O2) maximal 1) b = 2 ∨
    (O2.trajectory seedA (Contract.empty O2) maximal 1) a = 2 ∧
    (O2.trajectory seedA (Contract.empty O2) maximal 1) b = 2
  decide
theorem invariant_step : ∀ s ∈ invariant,
    O2.step s (maximal.choose s) ∅ ∈ invariant := by
  intro s hs
  unfold invariant at hs ⊢
  rcases hs with h | h
  · have he : s = state12 := by
      funext c
      cases c <;> simp [state12, h.1, h.2]
    subst s
    change (O2.step state12 (maximal.choose state12) ∅) a = 1 ∧
      (O2.step state12 (maximal.choose state12) ∅) b = 2 ∨
      (O2.step state12 (maximal.choose state12) ∅) a = 2 ∧
      (O2.step state12 (maximal.choose state12) ∅) b = 2
    decide
  · have he : s = state22 := by
      funext c
      cases c <;> simp [state22, h.1, h.2]
    subst s
    change (O2.step state22 (maximal.choose state22) ∅) a = 1 ∧
      (O2.step state22 (maximal.choose state22) ∅) b = 2 ∨
      (O2.step state22 (maximal.choose state22) ∅) a = 2 ∧
      (O2.step state22 (maximal.choose state22) ∅) b = 2
    decide
theorem invariant_safe : ∀ s ∈ invariant, both ⊆ O2.present s := by
  intro s hs
  rcases hs with h | h
  all_goals rcases h with ⟨ha, hb⟩
  all_goals intro c hc
  all_goals cases c <;> simp_all [both, Operational.present]

theorem W1_L2_self_carried : O2.SelfCarried seedA both :=
  O2.positive_certificate seedA both maximal 1 invariant
    invariant_start invariant_step invariant_safe

theorem W1_round_zero_lacks_b : b ∉ O2.present (O2.init seedA) := by decide

theorem W1_maximal_rounds_one_to_eight :
    ∀ t, 1 ≤ t → t ≤ 8 → both ⊆
      O2.present (O2.trajectory seedA (Contract.empty O2) maximal t) := by
  intro t ht _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hs : ∀ n, O2.trajectory seedA (Contract.empty O2) maximal (1+n) ∈ invariant := by
    intro m
    induction m with
    | zero => simpa using invariant_start
    | succ m ih => simpa [Nat.add_succ, Operational.trajectory] using invariant_step _ ih
  exact invariant_safe _ (hs n)

end SelfCarried.W1
