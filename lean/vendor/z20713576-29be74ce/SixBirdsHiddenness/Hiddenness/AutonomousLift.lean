import SixBirdsHiddenness.Hiddenness.HistorySpace

/-!
Hiddenness paper §3 — module AutonomousLift.

Autonomous lift records and the four named lift families.
-/

namespace SixBirdsHiddenness.Hiddenness.AutonomousLift

open SixBirdsHiddenness.Hiddenness.HistorySpace

/-- An autonomous lift `L = (gen_L, sigma_L, replay_L)` over a history
space, with a deterministic generator represented as a function, an
internal determining-state readout, and FATCD replay audit data.
The numeric machine/time fields are records, not checked TM semantics. -/
structure autonomousLift {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    (H : historySpace σ LiftStateFamily) where
  State : Type x
  gen_L : State → H.History
  gen_L_polynomialTime : ∀ s : State, H.polynomialTimeHistory (gen_L s)
  sigma_L : H.History → State
  replay_L : F2FATCD
  machineIndex : Nat
  timeCertificate : Nat
  selfGeneratingSubstrate : Prop
  usesExternalInput : Prop
  feedbackCoupled : Prop
  internalStateInfluencesGeneratedInstance : Prop
  usesInternalSeed : Prop
  internalSeedVisibility : F3VisibilityTag
  plantsWitnessContent : Prop
  witnessContentVisibility : F3VisibilityTag

/-- Lift A: `gen_L` generates instances internally from the lift's own
state and uses no external input. -/
def liftFamilyA {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H) : Prop :=
  L.selfGeneratingSubstrate ∧ ¬ L.usesExternalInput

/-- Lift B: `gen_L` is feedback-coupled, with internal state influencing
the generated instance. -/
def liftFamilyB {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H) : Prop :=
  L.feedbackCoupled ∧ L.internalStateInfluencesGeneratedInstance

/-- Lift C: `gen_L` uses an internal seed for randomness, and that seed
is suppressed from current observation. -/
def liftFamilyC {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H) : Prop :=
  L.usesInternalSeed ∧
    L.internalSeedVisibility = (SixBirdsIII.VisibilityTag.suppressed : F3VisibilityTag)

/-- Lift D: `gen_L` plants witness content into the generated instance
and suppresses that witness content from current observation. -/
def liftFamilyD {σ : substrate.{u, v}}
    {LiftStateFamily : (input : σ.Instance) → σ.solverPrefixTrace input → Type w}
    {H : historySpace σ LiftStateFamily}
    (L : autonomousLift H) : Prop :=
  L.plantsWitnessContent ∧
    L.witnessContentVisibility = (SixBirdsIII.VisibilityTag.suppressed : F3VisibilityTag)

end SixBirdsHiddenness.Hiddenness.AutonomousLift
