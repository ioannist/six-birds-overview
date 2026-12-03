import SelfCarried.Rules
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-D6: lifetimes, finite or unbounded firing capacity, and allowed exterior supply. -/
structure Operational (C R : Type) [Fintype C] [Fintype R] where
  rules : Rules C R
  lifetime : C → Nat
  lifetime_pos : ∀ c, 1 ≤ lifetime c
  capacity : Option Nat
  exterior : Finset C

/-- D1-D6: a state assigns remaining lifetimes. -/
abbrev State (C : Type) := C → Nat

/-- D1-D6: capabilities with positive remaining lifetime. -/
def Operational.present (O : Operational C R) (s : State C) : Finset C :=
  Finset.univ.filter (fun c => 0 < s c)

/-- D1-D6: rules whose realized premises are currently present. -/
def Operational.enabled (O : Operational C R) (s : State C) : Finset R :=
  Finset.univ.filter (fun r => O.rules.realizedPremises r ⊆ O.present s)

/-- D1-D6: admitted firing sets satisfy enablement and capacity. -/
def Operational.Admissible (O : Operational C R) (s : State C) (F : Finset R) : Prop :=
  F ⊆ O.enabled s ∧ ∀ k, O.capacity = some k → F.card ≤ k

/-- D1-D6: exactly the transition in D1-D6, including natural subtraction. -/
def Operational.step (O : Operational C R) (s : State C) (F : Finset R)
    (E : Finset C) : State C := fun c =>
  if c ∈ F.image O.rules.output ∪ E then O.lifetime c else s c - 1

/-- D1-D6: initialization from the supplied seed. -/
def Operational.init (O : Operational C R) (B : Finset C) : State C :=
  fun c => if c ∈ B then O.lifetime c else 0

/-- D1-D6/D8: a state belongs to the finite lifetime-bounded state space. -/
def Operational.Bounded (O : Operational C R) (s : State C) : Prop :=
  ∀ c, s c ≤ O.lifetime c

/-- Every transition from a bounded state remains lifetime-bounded. -/
theorem Operational.step_bounded (O : Operational C R) (s : State C)
    (hs : O.Bounded s) (F : Finset R) (E : Finset C) :
    O.Bounded (O.step s F E) := by
  intro c
  have hc := hs c
  simp only [Operational.step]
  split_ifs <;> omega

/-- Initial states are lifetime-bounded. -/
theorem Operational.init_bounded (O : Operational C R) (B : Finset C) :
    O.Bounded (O.init B) := by
  intro c
  simp only [Operational.init]
  split_ifs <;> omega

/-- D1-D6: an exterior contract is fixed independently of firing choices. -/
structure Contract (O : Operational C R) where
  input : Nat → Finset C
  allowed : ∀ t, input t ⊆ O.exterior

/-- D1-D8: the empty contract for self-carriage. -/
def Contract.empty (O : Operational C R) : Contract O where
  input := fun _ => ∅
  allowed := by simp

/-- D1-D9: constant allowed exterior supply. -/
def Contract.constant (O : Operational C R) (X : Finset C)
    (hX : X ⊆ O.exterior) : Contract O where
  input := fun _ => X
  allowed := fun _ => hX

/-- D1-D9: a contract is subsidized when at least one transition receives input. -/
def Contract.Subsidized {O : Operational C R} (E : Contract O) : Prop :=
  ∃ t, E.input t ≠ ∅

/-- D1-D6: a run indexes `E t` by the transition `s t → s (t+1)`. -/
structure Run (O : Operational C R) (B : Finset C) (E : Contract O) where
  states : Nat → State C
  fires : Nat → Finset R
  initial : states 0 = O.init B
  admissible : ∀ t, O.Admissible (states t) (fires t)
  successor : ∀ t, states (t+1) = O.step (states t) (fires t) (E.input t)

/-- Every state of every admissible run lies in the finite bounded space. -/
theorem Run.bounded {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (t : Nat) : O.Bounded (ρ.states t) := by
  induction t with
  | zero => simpa [ρ.initial] using O.init_bounded B
  | succ t ih =>
      rw [ρ.successor]
      exact O.step_bounded _ ih _ _

/-- D1-D6: a time-indexed policy with an admissible choice at every state. -/
structure Policy (O : Operational C R) where
  choose : Nat → State C → Finset R
  admissible : ∀ t s, O.Admissible s (choose t s)

/-- D1-D6: a positional policy ignores the round number. -/
structure PositionalPolicy (O : Operational C R) where
  choose : State C → Finset R
  admissible : ∀ s, O.Admissible s (choose s)

/-- D1-D6: the state sequence driven by a positional policy and a contract. -/
def Operational.trajectory (O : Operational C R) (B : Finset C) (E : Contract O)
    (π : PositionalPolicy O) : Nat → State C
  | 0 => O.init B
  | n + 1 => O.step (O.trajectory B E π n) (π.choose (O.trajectory B E π n)) (E.input n)

/-- D1-D6: a positional policy determines an admissible run. -/
def Operational.runOfPolicy (O : Operational C R) (B : Finset C) (E : Contract O)
    (π : PositionalPolicy O) : Run O B E where
  states := O.trajectory B E π
  fires := fun t => π.choose (O.trajectory B E π t)
  initial := rfl
  admissible := fun t => π.admissible _
  successor := fun t => rfl

/-- D1-D7: firing receipt for transition number `t+1`. -/
structure FiringEvent (O : Operational C R) where
  time : Nat
  rule : R
  deriving DecidableEq

/-- D1-D7: the firing event's realized premise snapshot. -/
def FiringEvent.realizedPremises {O : Operational C R} (e : FiringEvent O) : Finset C :=
  O.rules.realizedPremises e.rule

/-- D1-D7: the firing event's output. -/
def FiringEvent.output {O : Operational C R} (e : FiringEvent O) : C :=
  O.rules.output e.rule

/-- D1-D7: exterior receipt for transition number `t+1`. -/
structure ExteriorEvent (C : Type) where
  time : Nat
  capability : C

/-- D1-D7: the event log of one transition. -/
def Run.firingEvents {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (t : Nat) : Finset (FiringEvent O) :=
  (ρ.fires t).image (fun r => ⟨t+1, r⟩)

/-- D1-D7: exterior events of one transition. -/
def Run.exteriorEvents {O : Operational C R} {B : Finset C} {E : Contract O}
    (_ : Run O B E) (t : Nat) : Finset (Nat × C) :=
  (E.input t).image (fun c => (t+1, c))

/-- D1-D7: publicly observed presence at each round. -/
def Run.publicOutput {O : Operational C R} {B : Finset C} {E : Contract O}
    (ρ : Run O B E) (Obs : Finset C) (t : Nat) : Finset C :=
  O.present (ρ.states t) ∩ Obs

/-- D1-D8: eventual perpetual presence under the empty contract. -/
def Operational.SelfCarried (O : Operational C R) (B T : Finset C) : Prop :=
  ∃ ρ : Run O B (Contract.empty O), ∃ t₀, ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t)

/-- D1-D8: existential viability kernel as the union of safe, successor-closed sets. -/
def Operational.ExistentialKernel (O : Operational C R) (T : Finset C) : Set (State C) :=
  {s | ∃ V : Set (State C), s ∈ V ∧
    (∀ u ∈ V, O.Bounded u) ∧
    (∀ u ∈ V, T ⊆ O.present u) ∧
    (∀ u ∈ V, ∃ F, O.Admissible u F ∧ O.step u F ∅ ∈ V)}

/-- D1-D9: eventual perpetual presence under a constant supply. -/
def Operational.Sustained (O : Operational C R) (B T X : Finset C)
    (hX : X ⊆ O.exterior) : Prop :=
  ∃ ρ : Run O B (Contract.constant O X hX), ∃ t₀,
    ∀ t, t₀ ≤ t → T ⊆ O.present (ρ.states t)

/-- D1-D9: union of supplied-support subsets of realized reachability from `B ∪ X`. -/
def Operational.SuppliedSupport (O : Operational C R) (B X : Finset C) : Finset C :=
  (Finset.univ.filter (fun Y : Finset C =>
    Y ⊆ O.rules.reachPlusFinset (B ∪ X) ∧ Y ⊆ O.rules.Gplus Y ∪ X)).biUnion id

/-- D1-D8: a positional invariant is a positive self-carriage certificate. -/
theorem Operational.positive_certificate (O : Operational C R) (B T : Finset C)
    (π : PositionalPolicy O) (t₀ : Nat) (V : Set (State C))
    (hstart : O.trajectory B (Contract.empty O) π t₀ ∈ V)
    (hstep : ∀ s ∈ V, O.step s (π.choose s) ∅ ∈ V)
    (hsafe : ∀ s ∈ V, T ⊆ O.present s) : O.SelfCarried B T := by
  refine ⟨O.runOfPolicy B (Contract.empty O) π, t₀, ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hstay : ∀ n, O.trajectory B (Contract.empty O) π (t₀+n) ∈ V := by
    intro m
    induction m with
    | zero => simpa using hstart
    | succ m ih =>
        simpa [Nat.add_succ, Operational.trajectory] using hstep _ ih
  exact hsafe _ (hstay n)

/-- D1-D9: a positional invariant under constant supply certifies sustainment. -/
theorem Operational.positive_supply_certificate (O : Operational C R) (B T X : Finset C)
    (hX : X ⊆ O.exterior) (π : PositionalPolicy O) (t₀ : Nat) (V : Set (State C))
    (hstart : O.trajectory B (Contract.constant O X hX) π t₀ ∈ V)
    (hstep : ∀ s ∈ V, O.step s (π.choose s) X ∈ V)
    (hsafe : ∀ s ∈ V, T ⊆ O.present s) : O.Sustained B T X hX := by
  refine ⟨O.runOfPolicy B (Contract.constant O X hX) π, t₀, ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hstay : ∀ n, O.trajectory B (Contract.constant O X hX) π (t₀+n) ∈ V := by
    intro m
    induction m with
    | zero => simpa using hstart
    | succ m ih =>
        simpa [Nat.add_succ, Operational.trajectory, Contract.constant] using hstep _ ih
  exact hsafe _ (hstay n)

/-- D1-D8: a closed trap with a decreasing natural rank excludes self-carriage. -/
theorem Operational.negative_trap_rank (O : Operational C R) (B T : Finset C)
    (U : Set (State C)) (rk : State C → Nat)
    (hinit : O.init B ∈ U)
    (hclosed : ∀ s ∈ U, ∀ F, O.Admissible s F → O.step s F ∅ ∈ U)
    (hdec : ∀ s ∈ U, T ⊆ O.present s → ∀ F, O.Admissible s F →
      rk (O.step s F ∅) < rk s) : ¬ O.SelfCarried B T := by
  rintro ⟨ρ, t₀, hsafe⟩
  have hU : ∀ t, ρ.states t ∈ U := by
    intro t
    induction t with
    | zero => simpa [ρ.initial] using hinit
    | succ t ih => simpa [ρ.successor, Contract.empty] using hclosed _ ih _ (ρ.admissible t)
  have hdrop (t : Nat) (ht : t₀ ≤ t) : rk (ρ.states (t+1)) < rk (ρ.states t) := by
    rw [ρ.successor]
    exact hdec _ (hU t) (hsafe t ht) _ (ρ.admissible t)
  have hbound : ∀ n, rk (ρ.states (t₀+n)) + n ≤ rk (ρ.states t₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hd : rk (ρ.states (t₀+(n+1))) < rk (ρ.states (t₀+n)) := by
          simpa only [Nat.add_succ] using hdrop (t₀+n) (Nat.le_add_right _ _)
        omega
  have := hbound (rk (ρ.states t₀)+1)
  omega

/-- D1-D9: the same trap/rank obstruction under a fixed constant supply. -/
theorem Operational.negative_supply_trap_rank (O : Operational C R) (B T X : Finset C)
    (hX : X ⊆ O.exterior) (U : Set (State C)) (rk : State C → Nat)
    (hinit : O.init B ∈ U)
    (hclosed : ∀ s ∈ U, ∀ F, O.Admissible s F → O.step s F X ∈ U)
    (hdec : ∀ s ∈ U, T ⊆ O.present s → ∀ F, O.Admissible s F →
      rk (O.step s F X) < rk s) : ¬ O.Sustained B T X hX := by
  rintro ⟨ρ, t₀, hsafe⟩
  have hU : ∀ t, ρ.states t ∈ U := by
    intro t
    induction t with
    | zero => simpa [ρ.initial] using hinit
    | succ t ih => simpa [ρ.successor, Contract.constant] using hclosed _ ih _ (ρ.admissible t)
  have hdrop (t : Nat) (ht : t₀ ≤ t) : rk (ρ.states (t+1)) < rk (ρ.states t) := by
    rw [ρ.successor]
    exact hdec _ (hU t) (hsafe t ht) _ (ρ.admissible t)
  have hbound : ∀ n, rk (ρ.states (t₀+n)) + n ≤ rk (ρ.states t₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hd : rk (ρ.states (t₀+(n+1))) < rk (ρ.states (t₀+n)) := by
          simpa only [Nat.add_succ] using hdrop (t₀+n) (Nat.le_add_right _ _)
        omega
  have := hbound (rk (ρ.states t₀)+1)
  omega

end SelfCarried
