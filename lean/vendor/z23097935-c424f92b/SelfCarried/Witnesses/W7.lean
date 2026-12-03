import SelfCarried.Operational
import Mathlib.Tactic

namespace SelfCarried.W7

theorem W7_density_below_one :
    (1 / 2 : ℚ) + 1 / 3 + 1 / 7 < 1 := by norm_num

theorem W7_density_above_one :
    (3 / 2 : ℚ) > 1 := by norm_num

variable {C : Type} [Fintype C] [DecidableEq C]

def selfRules : Rules C C where
  premises := fun c => {c}
  output := id
  realizer := id

def scheduler (L : C → Nat) (hL : ∀ c, 1 ≤ L c) : Operational C C where
  rules := selfRules
  lifetime := L
  lifetime_pos := hL
  capacity := some 1
  exterior := ∅

/-- Finite bounded state space for the capacity-one scheduling witnesses. -/
abbrev BState (L : C → Nat) := ∀ c, Fin (L c + 1)

def BState.toState {L : C → Nat} (s : BState L) : State C := fun c => s c

def BState.ofState {L : C → Nat} (s : State C)
    (h : ∀ c, s c ≤ L c) : BState L :=
  fun c => ⟨s c, by have hc := h c; omega⟩

theorem BState.ofState_toState {L : C → Nat} (s : State C)
    (h : ∀ c, s c ≤ L c) : (BState.ofState s h).toState = s := by
  funext c
  rfl

def BState.step {L : C → Nat} (hL : ∀ c, 1 ≤ L c)
    (s : BState L) (F : Finset C) : BState L :=
  BState.ofState ((scheduler L hL).step s.toState F ∅)
    ((scheduler L hL).step_bounded s.toState (fun c => Nat.lt_succ_iff.mp (s c).isLt) F ∅)

def viable (L : C → Nat) (hL : ∀ c, 1 ≤ L c) (T : Finset C)
    (moves : List (Finset C)) :
    Nat → Finset (BState L)
  | 0 => Finset.univ.filter (fun s => T ⊆ (scheduler L hL).present s.toState)
  | n+1 => Finset.univ.filter (fun s =>
      T ⊆ (scheduler L hL).present s.toState ∧
      moves.any (fun F =>
        decide (F ⊆ (scheduler L hL).enabled s.toState ∧ F.card ≤ 1) &&
        decide (s.step hL F ∈ viable L hL T moves n)) = true)

theorem viable_of_safe_path (L : C → Nat) (hL : ∀ c, 1 ≤ L c)
    (B T : Finset C) (moves : List (Finset C))
    (hmoves : ∀ F : Finset C, F.card ≤ 1 → F ∈ moves)
    (run : Run (scheduler L hL) B (Contract.empty (scheduler L hL)))
    (n t : Nat)
    (hsafe : ∀ j, j ≤ n → T ⊆ (scheduler L hL).present (run.states (t+j))) :
    BState.ofState (run.states t) (run.bounded t) ∈
      viable L hL T moves n := by
  induction n generalizing t with
  | zero =>
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [BState.ofState_toState]
      simpa only [Nat.add_zero] using hsafe 0 (by omega)
  | succ n ih =>
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_univ _
      constructor
      · simpa [BState.ofState_toState] using hsafe 0 (Nat.zero_le _)
      · apply List.any_eq_true.mpr
        let F := run.fires t
        have hF := run.admissible t
        refine ⟨F, hmoves F (hF.2 1 rfl), ?_⟩
        have hnext : BState.ofState (run.states (t+1))
            (run.bounded (t+1)) ∈ viable L hL T moves n := by
          apply ih (t+1)
          intro j hj
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            hsafe (j+1) (by omega)
        have hstep : (BState.ofState (run.states t)
            (run.bounded t)).step hL F =
            BState.ofState (run.states (t+1))
              (run.bounded (t+1)) := by
          funext c
          apply Fin.ext
          change (scheduler L hL).step
            (BState.ofState (run.states t) (run.bounded t)).toState F ∅ c =
            run.states (t+1) c
          rw [BState.ofState_toState, run.successor]
          rfl
        have hadm : F ⊆ (scheduler L hL).enabled (run.states t) ∧ F.card ≤ 1 :=
          ⟨hF.1, hF.2 1 rfl⟩
        simpa [BState.ofState_toState, hadm, hstep, hnext]

theorem no_self_carriage_of_viable_empty (L : C → Nat) (hL : ∀ c, 1 ≤ L c)
    (B T : Finset C) (moves : List (Finset C)) (n : Nat)
    (hmoves : ∀ F : Finset C, F.card ≤ 1 → F ∈ moves)
    (hempty : viable L hL T moves n = ∅) :
    ¬ (scheduler L hL).SelfCarried B T := by
  rintro ⟨run, t₀, hsafe⟩
  have hpath := viable_of_safe_path L hL B T moves hmoves run n t₀
    (by intro j hj; exact hsafe (t₀+j) (Nat.le_add_right _ _))
  rw [hempty] at hpath
  simpa using hpath

def oneMovePolicy (L : C → Nat) (hL : ∀ c, 1 ≤ L c)
    (pick : State C → C) : PositionalPolicy (scheduler L hL) where
  choose := fun s => (scheduler L hL).enabled s ∩ {pick s}
  admissible := by
    intro s
    constructor
    · exact Finset.inter_subset_left
    · intro k hk
      have hcard : ((scheduler L hL).enabled s ∩ {pick s}).card ≤ 1 := by
        calc
          _ ≤ ({pick s} : Finset C).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := by simp
      change (some 1 : Option Nat) = some k at hk
      cases Option.some.inj hk
      exact hcard

namespace Three

def L222 : Fin 3 → Nat := fun _ => 2
def L237 : Fin 3 → Nat := fun | 0 => 2 | 1 => 3 | _ => 7
def h222 : ∀ c, 1 ≤ L222 c := by decide
def h237 : ∀ c, 1 ≤ L237 c := by decide
def target : Finset (Fin 3) := {0,1,2}
def moves : List (Finset (Fin 3)) := [∅, {0}, {1}, {2}]

theorem W7_4_finite_obstruction : viable L222 h222 target moves 2 = ∅ := by decide
set_option maxRecDepth 8192 in
theorem W7_1_finite_obstruction : viable L237 h237 target moves 9 = ∅ := by decide

theorem moves_complete : ∀ F : Finset (Fin 3), F.card ≤ 1 → F ∈ moves := by
  intro F h
  fin_cases F <;> simp_all [moves] <;> decide

theorem W7_4_not_self_carried :
    ¬ (scheduler L222 h222).SelfCarried target target :=
  no_self_carriage_of_viable_empty L222 h222 target target moves 2
    moves_complete W7_4_finite_obstruction

theorem W7_1_pinwheel_M7_not_self_carried :
    ¬ (scheduler L237 h237).SelfCarried target target :=
  no_self_carriage_of_viable_empty L237 h237 target target moves 9
    moves_complete W7_1_finite_obstruction

def L333 : Fin 3 → Nat := fun _ => 3
def h333 : ∀ c, 1 ≤ L333 c := by decide
def pick : State (Fin 3) → Fin 3 := fun s =>
  if s 0 ≤ s 1 ∧ s 0 ≤ s 2 then 0 else if s 1 ≤ s 2 then 1 else 2
def policy : PositionalPolicy (scheduler L333 h333) :=
  oneMovePolicy L333 h333 pick

def s0 : State (Fin 3) := fun _ => 3
def s1 : State (Fin 3) := fun | 0 => 3 | _ => 2
def s2 : State (Fin 3) := fun | 0 => 2 | 1 => 3 | _ => 1
def s3 : State (Fin 3) := fun | 0 => 1 | 1 => 2 | _ => 3
def s4 : State (Fin 3) := fun | 0 => 3 | 1 => 1 | _ => 2
def V : Set (State (Fin 3)) := {s | s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4}

theorem W7_5_start :
    (scheduler L333 h333).trajectory target (Contract.empty _) policy 0 ∈ V := by
  left
  funext c
  fin_cases c <;> decide

theorem W7_5_stay : ∀ s ∈ V,
    (scheduler L333 h333).step s (policy.choose s) ∅ ∈ V := by
  intro s hs
  rcases hs with h | h | h | h | h <;> subst s
  · right; left; funext c; fin_cases c <;> decide
  · right; right; left; funext c; fin_cases c <;> decide
  · right; right; right; left; funext c; fin_cases c <;> decide
  · right; right; right; right; funext c; fin_cases c <;> decide
  · right; right; left; funext c; fin_cases c <;> decide

theorem W7_5_safe : ∀ s ∈ V, target ⊆ (scheduler L333 h333).present s := by
  intro s hs
  rcases hs with h | h | h | h | h <;> subst s
  all_goals decide

theorem W7_5_round_robin_self_carried :
    (scheduler L333 h333).SelfCarried target target :=
  (scheduler L333 h333).positive_certificate target target policy 0 V
    W7_5_start W7_5_stay W7_5_safe

end Three

namespace Two

def L23 : Fin 2 → Nat := fun | 0 => 2 | _ => 3
def h23 : ∀ c, 1 ≤ L23 c := by decide
def target : Finset (Fin 2) := {0,1}
def pick : State (Fin 2) → Fin 2 := fun s => if s 0 = 1 then 0 else 1
def policy : PositionalPolicy (scheduler L23 h23) :=
  oneMovePolicy L23 h23 pick

def s0 : State (Fin 2) := fun | 0 => 2 | _ => 3
def s1 : State (Fin 2) := fun | 0 => 1 | _ => 3
def s2 : State (Fin 2) := fun | 0 => 2 | _ => 2
def V : Set (State (Fin 2)) := {s | s = s0 ∨ s = s1 ∨ s = s2}

theorem W7_3_start :
    (scheduler L23 h23).trajectory target (Contract.empty _) policy 0 ∈ V := by
  left
  funext c
  fin_cases c <;> decide

theorem W7_3_stay : ∀ s ∈ V,
    (scheduler L23 h23).step s (policy.choose s) ∅ ∈ V := by
  intro s hs
  rcases hs with h | h | h <;> subst s
  · right; left; funext c; fin_cases c <;> decide
  · right; right; funext c; fin_cases c <;> decide
  · right; left; funext c; fin_cases c <;> decide

theorem W7_3_safe : ∀ s ∈ V, target ⊆ (scheduler L23 h23).present s := by
  intro s hs
  rcases hs with h | h | h <;> subst s
  all_goals decide

theorem W7_3_self_carried :
    (scheduler L23 h23).SelfCarried target target :=
  (scheduler L23 h23).positive_certificate target target policy 0 V
    W7_3_start W7_3_stay W7_3_safe

end Two

end SelfCarried.W7
