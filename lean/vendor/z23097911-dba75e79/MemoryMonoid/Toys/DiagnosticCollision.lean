import MemoryMonoid.DiagnosticInsufficiency
import Lean.Elab.Tactic.Omega
import MemoryMonoid.Toys.EmergentCoherence

namespace MemoryMonoid.Toys

inductive ThreeState where
  | a
  | b
  | c
  deriving DecidableEq, Repr, Fintype, Nonempty

/-- Swap `a,b` and fix `c`. -/
def swapFix : Transformation ThreeState
  | .a => .b
  | .b => .a
  | .c => .c

/-- Transient chain `a -> b -> c <- c`. -/
def transientChain : Transformation ThreeState
  | .a => .b
  | .b => .c
  | .c => .c

/-- Exact `(0,2)` certificate for the swap-plus-fixed-point map. -/
def swapFixHeightPeriod : HeightPeriodCertificate swapFix where
  height := 0
  period := 2
  period_pos := by omega
  image_stable := by
    intro x
    constructor
    · intro _
      cases x with
      | a => exact ⟨ThreeState.b, rfl⟩
      | b => exact ⟨ThreeState.a, rfl⟩
      | c => exact ⟨ThreeState.c, rfl⟩
    · exact imageAt_succ_subset swapFix 0
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    omega
  period_minimal := by
    intro p hp hlt hrec
    have hp1 : p = 1 := by omega
    subst p
    have h := congrFun hrec ThreeState.a
    cases h

/-- Exact `(2,1)` certificate for the transient chain. -/
def transientHeightPeriod : HeightPeriodCertificate transientChain where
  height := 2
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | b =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | c =>
        constructor <;> intro _ <;> exact ⟨ThreeState.a, rfl⟩
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hkCases : k = 0 ∨ k = 1 := by omega
    rcases hkCases with rfl | rfl
    · intro hStable
      have hx : ImageAt transientChain 0 ThreeState.a := ⟨ThreeState.a, rfl⟩
      rcases (hStable ThreeState.a).mp hx with ⟨y, hy⟩
      cases y <;> cases hy
    · intro hStable
      have hx : ImageAt transientChain 1 ThreeState.b := ⟨ThreeState.a, rfl⟩
      rcases (hStable ThreeState.b).mp hx with ⟨y, hy⟩
      cases y <;> cases hy
  period_minimal := by
    intro p hp hlt
    omega

/-- Both three-state controls have the same old quotient/action panel. -/
def threeStateLegacyPanel : LegacyLoopPanel where
  currentClasses := 1
  predictiveClasses := 3
  maximumCurrentFiber := 3
  predictiveWitnessPairs := 3
  generatorCount := 1
  currentMovedNumerator := 0
  currentMovedDenominator := 3
  predictiveMovedNumerator := 2
  predictiveMovedDenominator := 3

/-- Both maps move exactly the two named states. -/
theorem swapFix_moves_two :
    swapFix ThreeState.a ≠ ThreeState.a ∧
    swapFix ThreeState.b ≠ ThreeState.b ∧
    swapFix ThreeState.c = ThreeState.c := by
  exact ⟨by decide, by decide, rfl⟩

theorem transientChain_moves_two :
    transientChain ThreeState.a ≠ ThreeState.a ∧
    transientChain ThreeState.b ≠ ThreeState.b ∧
    transientChain ThreeState.c = ThreeState.c := by
  exact ⟨by decide, by decide, rfl⟩

/-- Element-level collision: the same moved-state diagnostic masks different
canonical height-period pairs. -/
theorem MCM_04_three_state_height_period_collision :
    swapFixHeightPeriod.height = 0 ∧
    swapFixHeightPeriod.period = 2 ∧
    transientHeightPeriod.height = 2 ∧
    transientHeightPeriod.period = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negative-control idempotent `u=(0,0,0,3)`. -/
def diagnosticU : Transformation CoherenceState
  | .a => .a
  | .b => .a
  | .c => .a
  | .d => .d

/-- Negative-control idempotent `v=(0,0,2,0)`. -/
def diagnosticV : Transformation CoherenceState
  | .a => .a
  | .b => .a
  | .c => .c
  | .d => .a

/-- Their mixed products are the constant-to-`a` transformation. -/
def diagnosticZero : Transformation CoherenceState
  | .a | .b | .c | .d => .a

@[simp] theorem diagnosticU_idempotent :
    Transformation.comp diagnosticU diagnosticU = diagnosticU := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticV_idempotent :
    Transformation.comp diagnosticV diagnosticV = diagnosticV := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticU_after_V :
    Transformation.comp diagnosticU diagnosticV = diagnosticZero := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticV_after_U :
    Transformation.comp diagnosticV diagnosticU = diagnosticZero := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticZero_idempotent :
    Transformation.comp diagnosticZero diagnosticZero = diagnosticZero := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticZero_after_U :
    Transformation.comp diagnosticZero diagnosticU = diagnosticZero := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticZero_after_V :
    Transformation.comp diagnosticZero diagnosticV = diagnosticZero := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticU_after_zero :
    Transformation.comp diagnosticU diagnosticZero = diagnosticZero := by
  funext x
  cases x <;> rfl

@[simp] theorem diagnosticV_after_zero :
    Transformation.comp diagnosticV diagnosticZero = diagnosticZero := by
  funext x
  cases x <;> rfl

/-- Exact identity certificate on the four-state control carrier. -/
def diagnosticIdentityHeightPeriod :
    HeightPeriodCertificate
      (Transformation.identity : Transformation CoherenceState) where
  height := 0
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    constructor
    · intro _
      exact ⟨x, rfl⟩
    · exact imageAt_succ_subset Transformation.identity 0
  recurrence := by
    funext x
    rfl
  height_minimal := by
    intro k hk
    omega
  period_minimal := by
    intro p hp hlt
    omega

/-- Exact `(1,1)` certificate for `diagnosticU`. -/
def diagnosticUHeightPeriod : HeightPeriodCertificate diagnosticU where
  height := 1
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a => constructor <;> intro _ <;> exact ⟨CoherenceState.a, rfl⟩
    | b =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | c =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | d => constructor <;> intro _ <;> exact ⟨CoherenceState.d, rfl⟩
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    intro hStable
    have hx : ImageAt diagnosticU 0 CoherenceState.b := ⟨CoherenceState.b, rfl⟩
    rcases (hStable CoherenceState.b).mp hx with ⟨y, hy⟩
    cases y <;> cases hy
  period_minimal := by
    intro p hp hlt
    omega

/-- Exact `(1,1)` certificate for `diagnosticV`. -/
def diagnosticVHeightPeriod : HeightPeriodCertificate diagnosticV where
  height := 1
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a => constructor <;> intro _ <;> exact ⟨CoherenceState.a, rfl⟩
    | b =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | c => constructor <;> intro _ <;> exact ⟨CoherenceState.c, rfl⟩
    | d =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    intro hStable
    have hx : ImageAt diagnosticV 0 CoherenceState.d := ⟨CoherenceState.d, rfl⟩
    rcases (hStable CoherenceState.d).mp hx with ⟨y, hy⟩
    cases y <;> cases hy
  period_minimal := by
    intro p hp hlt
    omega

/-- Exact `(1,1)` certificate for the constant mixed product. -/
def diagnosticZeroHeightPeriod : HeightPeriodCertificate diagnosticZero where
  height := 1
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a => constructor <;> intro _ <;> exact ⟨CoherenceState.a, rfl⟩
    | b =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | c =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | d =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    intro hStable
    have hx : ImageAt diagnosticZero 0 CoherenceState.b := ⟨CoherenceState.b, rfl⟩
    rcases (hStable CoherenceState.b).mp hx with ⟨y, hy⟩
    cases y <;> cases hy
  period_minimal := by
    intro p hp hlt
    omega

/-- The exact four-element aperiodic control monoid. -/
def DiagnosticAperiodicAction (L : Transformation CoherenceState) : Prop :=
  L = Transformation.identity ∨
  L = diagnosticU ∨
  L = diagnosticV ∨
  L = diagnosticZero

/-- Closure of the four displayed actions under composition. -/
def diagnosticAperiodicMonoid : TransformationMonoid CoherenceState where
  Mem := DiagnosticAperiodicAction
  identity_mem := Or.inl rfl
  comp_mem := by
    intro before after hBefore hAfter
    rcases hBefore with rfl | rfl | rfl | rfl <;>
      rcases hAfter with rfl | rfl | rfl | rfl <;>
      simp [DiagnosticAperiodicAction]

/-- The negative-control monoid is aperiodic. -/
theorem diagnosticAperiodicMonoid_aperiodic :
    Aperiodic diagnosticAperiodicMonoid := by
  intro L hL C
  rcases hL with rfl | rfl | rfl | rfl
  · exact (heightPeriodCertificate_unique C diagnosticIdentityHeightPeriod).2
  · exact (heightPeriodCertificate_unique C diagnosticUHeightPeriod).2
  · exact (heightPeriodCertificate_unique C diagnosticVHeightPeriod).2
  · exact (heightPeriodCertificate_unique C diagnosticZeroHeightPeriod).2

/-- The negative control is active. -/
theorem diagnosticAperiodicMonoid_active :
    TransformationMonoid.Active diagnosticAperiodicMonoid := by
  refine ⟨diagnosticU, Or.inr (Or.inl rfl), ?_⟩
  intro h
  have hx := congrFun h CoherenceState.b
  cases hx

/-- The two four-state catalogs share this old interface/action panel. -/
def fourStateLegacyPanel : LegacyLoopPanel where
  currentClasses := 1
  predictiveClasses := 4
  maximumCurrentFiber := 4
  predictiveWitnessPairs := 6
  generatorCount := 2
  currentMovedNumerator := 0
  currentMovedDenominator := 4
  predictiveMovedNumerator := 2
  predictiveMovedDenominator := 4

/-- The common strong per-generator marginal panel of the positive and negative
catalogs: each listed map moves two points, has rank two, height one, period
one, and is idempotent. -/
def idempotentPairMarginalPanel : List GeneratorMarginal :=
  [
    { movedCount := 2, rank := 2, height := 1, period := 1, idempotent := true },
    { movedCount := 2, rank := 2, height := 1, period := 1, idempotent := true }
  ]

/-- The positive catalog has a periodic generated element. -/
theorem positiveCatalog_hasPeriodic :
    HasPeriodicElement coherenceGeneratedMonoid := by
  exact ⟨coherenceComposite, coherenceComposite_periodic⟩

/-- The two catalogs have identical frozen loopwise panels but different
closure-level aperiodicity verdicts. -/
theorem generatorMarginals_do_not_determine_closure :
    HasPeriodicElement coherenceGeneratedMonoid ∧
    Aperiodic diagnosticAperiodicMonoid := by
  exact ⟨positiveCatalog_hasPeriodic, diagnosticAperiodicMonoid_aperiodic⟩

/-- Distinct names for the two equal three-state legacy panels. -/
def swapFixLegacyPanel : LegacyLoopPanel := threeStateLegacyPanel

def transientLegacyPanel : LegacyLoopPanel := threeStateLegacyPanel

/-- Distinct names for the equal four-state catalog panels. -/
def coherenceCatalogLegacyPanel : LegacyLoopPanel := fourStateLegacyPanel

def aperiodicCatalogLegacyPanel : LegacyLoopPanel := fourStateLegacyPanel

/-- Distinct names for the equal strong generator-marginal panels. -/
def coherenceGeneratorMarginals : List GeneratorMarginal :=
  idempotentPairMarginalPanel

def aperiodicGeneratorMarginals : List GeneratorMarginal :=
  idempotentPairMarginalPanel

/-- The frozen diagnostic panels coincide definitionally. -/
theorem frozen_diagnostic_panels_equal :
    swapFixLegacyPanel = transientLegacyPanel ∧
    coherenceCatalogLegacyPanel = aperiodicCatalogLegacyPanel ∧
    coherenceGeneratorMarginals = aperiodicGeneratorMarginals := by
  exact ⟨rfl, rfl, rfl⟩

end MemoryMonoid.Toys
