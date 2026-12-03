import ResourceAccessibility.Lifecycle.RepeatedUse

namespace ResourceAccessibility.Lifecycle.Amortized

/-- A finite run prefix `[(a₁,s₁),...,(aₙ,sₙ)]` from initial state `s₀`. -/
abbrev RunPrefix (S : Type) := List (Int × S)

def FinalState {S : Type} (s0 : S) : RunPrefix S → S
  | [] => s0
  | (_, s) :: rest => FinalState s rest

def ActualCostSum {S : Type} : RunPrefix S → Int
  | [] => 0
  | (a, _) :: rest => a + ActualCostSum rest

/-- Amortized cost `aᵢ + Φ(sᵢ) - Φ(sᵢ₋₁)`. -/
def AmortizedCostAt {S : Type} (potential : S → Int) (previous : S)
    (step : Int × S) : Int :=
  step.fst + potential step.snd - potential previous

def AmortizedCostSum {S : Type} (potential : S → Int) (s0 : S) :
    RunPrefix S → Int
  | [] => 0
  | step :: rest =>
      AmortizedCostAt potential s0 step +
        AmortizedCostSum potential step.snd rest

def NonnegativePotential {S : Type} (potential : S → Int) : Prop :=
  ∀ s, 0 ≤ potential s

def NonnegativeActualCosts {S : Type} : RunPrefix S → Prop
  | [] => True
  | (a, _) :: rest => 0 ≤ a ∧ NonnegativeActualCosts rest

def AmortizedCostList {S : Type} (potential : S → Int) (s0 : S) :
    RunPrefix S → List Int
  | [] => []
  | step :: rest =>
      AmortizedCostAt potential s0 step ::
        AmortizedCostList potential step.snd rest

def AllLe : List Int → Int → Prop
  | [], _ => True
  | x :: xs, bound => x ≤ bound ∧ AllLe xs bound

def ScaleCost : Nat → Int → Int
  | 0, _ => 0
  | n + 1, bound => ScaleCost n bound + bound

/-- Foundations-VI G3, adapted verbatim to the operational namespace. -/
theorem telescoping_identity {S : Type} (potential : S → Int) (s0 : S)
    (run : RunPrefix S) :
    ActualCostSum run =
      AmortizedCostSum potential s0 run + potential s0 -
        potential (FinalState s0 run) := by
  induction run generalizing s0 with
  | nil => simp [ActualCostSum, AmortizedCostSum, FinalState]
  | cons step rest ih =>
      cases step with
      | mk actual next =>
          simp [ActualCostSum, AmortizedCostSum, AmortizedCostAt, FinalState]
          have tail := ih next
          omega

/-- Nonnegative final potential yields the usual finite-prefix upper bound. -/
theorem telescoping_bound {S : Type} (potential : S → Int)
    (nonnegative : NonnegativePotential potential) (s0 : S)
    (run : RunPrefix S) (_actual : NonnegativeActualCosts run) :
    ActualCostSum run ≤ AmortizedCostSum potential s0 run + potential s0 := by
  have identity := telescoping_identity potential s0 run
  have finalNonnegative : 0 ≤ potential (FinalState s0 run) :=
    nonnegative (FinalState s0 run)
  rw [identity]
  omega

theorem amortized_sum_le_scale {S : Type} (potential : S → Int)
    (s0 : S) (run : RunPrefix S) (bound : Int) :
    AllLe (AmortizedCostList potential s0 run) bound →
      AmortizedCostSum potential s0 run ≤ ScaleCost run.length bound := by
  induction run generalizing s0 with
  | nil => intro _; simp [AmortizedCostSum, ScaleCost]
  | cons step rest ih =>
      cases step with
      | mk actual next =>
          intro all
          simp [AmortizedCostList, AllLe] at all
          have head : AmortizedCostAt potential s0 (actual, next) ≤ bound := all.left
          have tail : AmortizedCostSum potential next rest ≤
              ScaleCost rest.length bound := ih next all.right
          simp [AmortizedCostSum, ScaleCost]
          omega

/-- Uniform amortized step bounds imply a total actual-cost bound. -/
theorem uniform_actual_cost_bound {S : Type} (potential : S → Int)
    (nonnegative : NonnegativePotential potential) (s0 : S)
    (run : RunPrefix S) (bound : Int)
    (actual : NonnegativeActualCosts run) :
    AllLe (AmortizedCostList potential s0 run) bound →
      ActualCostSum run ≤ ScaleCost run.length bound + potential s0 := by
  intro all
  have h1 := telescoping_bound potential nonnegative s0 run actual
  have h2 := amortized_sum_le_scale potential s0 run bound all
  omega

/-- Countdown terminates for every start but has no one finite bound uniform in
the initial natural rank. -/
def countdownSteps (n : Nat) : Nat := n

theorem no_uniform_countdown_bound :
    ¬ ∃ bound : Nat, ∀ n : Nat, countdownSteps n ≤ bound := by
  rintro ⟨bound, hbound⟩
  have bad := hbound (bound + 1)
  simp [countdownSteps] at bad

/-- One abstract transition count does not bound an omitted encoded-operation
cost: the latter can be chosen above every proposed bound. -/
theorem one_step_does_not_bound_encoded_cost (bound : Nat) :
    ∃ encodedCost : Nat, 1 ≤ 1 ∧ bound < encodedCost := by
  exact ⟨bound + 1, Nat.le_refl 1, Nat.lt_succ_self bound⟩

end ResourceAccessibility.Lifecycle.Amortized
