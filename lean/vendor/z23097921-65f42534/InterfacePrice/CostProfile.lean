import InterfacePrice.Basic

/-!
# InterfacePrice.CostProfile

The structural interface quote uses an eight-coordinate natural-valued profile.
Lower is cheaper in every coordinate.  The order is intentionally partial.
A scalar score is available only through an explicit `ScalarizationPolicy`.
-/

namespace InterfacePrice

inductive InterfaceCostAxis where
  | finalReachedWidth
  | observationHorizon
  | distinctionLoss
  | residualDebt
  | liftCoherenceBurden
  | coverageBurden
  | conditioningBurden
  | protocolRounds
  deriving Repr, DecidableEq

abbrev InterfaceCostProfile := InterfaceCostAxis → Nat

namespace InterfaceCostProfile

def zero : InterfaceCostProfile := fun _ => 0

def add (p q : InterfaceCostProfile) : InterfaceCostProfile :=
  fun a => p a + q a

/-- `p` dominates `q` when `p` is no more expensive in every coordinate. -/
def Dominates (p q : InterfaceCostProfile) : Prop :=
  ∀ a, p a ≤ q a

def StrictlyDominates (p q : InterfaceCostProfile) : Prop :=
  p.Dominates q ∧ p ≠ q

def Incomparable (p q : InterfaceCostProfile) : Prop :=
  ¬ p.Dominates q ∧ ¬ q.Dominates p

@[simp] theorem dominates_refl (p : InterfaceCostProfile) : p.Dominates p :=
  fun _ => Nat.le_refl _

theorem dominates_trans {p q r : InterfaceCostProfile}
    (hpq : p.Dominates q) (hqr : q.Dominates r) : p.Dominates r :=
  fun a => Nat.le_trans (hpq a) (hqr a)

theorem dominates_antisymm {p q : InterfaceCostProfile}
    (hpq : p.Dominates q) (hqp : q.Dominates p) : p = q := by
  funext a
  exact Nat.le_antisymm (hpq a) (hqp a)

theorem strictlyDominates_irrefl (p : InterfaceCostProfile) :
    ¬ p.StrictlyDominates p := by
  intro h
  exact h.2 rfl

theorem strictlyDominates_trans {p q r : InterfaceCostProfile}
    (hpq : p.StrictlyDominates q)
    (hqr : q.StrictlyDominates r) : p.StrictlyDominates r := by
  refine ⟨dominates_trans hpq.1 hqr.1, ?_⟩
  intro hpr
  apply hpq.2
  have hqp : q.Dominates p := by
    rw [hpr]
    exact hqr.1
  exact dominates_antisymm hpq.1 hqp

@[simp] theorem zero_dominates (p : InterfaceCostProfile) : zero.Dominates p :=
  fun _ => Nat.zero_le _

theorem add_mono {p q r s : InterfaceCostProfile}
    (hpq : p.Dominates q) (hrs : r.Dominates s) :
    (p.add r).Dominates (q.add s) :=
  fun a => Nat.add_le_add (hpq a) (hrs a)

/-- A one-unit profile in one declared structural coordinate. -/
def axisUnit (axis : InterfaceCostAxis) : InterfaceCostProfile :=
  fun a => if a = axis then 1 else 0

abbrev widthUnit : InterfaceCostProfile := axisUnit .finalReachedWidth
abbrev horizonUnit : InterfaceCostProfile := axisUnit .observationHorizon

@[simp] theorem widthUnit_width : widthUnit .finalReachedWidth = 1 := by
  simp [widthUnit, axisUnit]

@[simp] theorem widthUnit_horizon : widthUnit .observationHorizon = 0 := by
  simp [widthUnit, axisUnit]

@[simp] theorem horizonUnit_width : horizonUnit .finalReachedWidth = 0 := by
  simp [horizonUnit, axisUnit]

@[simp] theorem horizonUnit_horizon : horizonUnit .observationHorizon = 1 := by
  simp [horizonUnit, axisUnit]

/-- The width and horizon basis profiles are exactly incomparable. -/
theorem width_horizon_incomparable :
    Incomparable widthUnit horizonUnit := by
  constructor
  · intro h
    have hbad : (1 : Nat) ≤ 0 := by
      simpa using h InterfaceCostAxis.finalReachedWidth
    exact (by decide : ¬ ((1 : Nat) ≤ 0)) hbad
  · intro h
    have hbad : (1 : Nat) ≤ 0 := by
      simpa using h InterfaceCostAxis.observationHorizon
    exact (by decide : ¬ ((1 : Nat) ≤ 0)) hbad


/-- Exact representation of componentwise dominance by one natural score. -/
def NatScoreRepresentsDominance
    (score : InterfaceCostProfile → Nat) : Prop :=
  ∀ p q, score p ≤ score q ↔ p.Dominates q

/-- No natural-number score preserves and reflects the full product order. -/
theorem no_nat_score_represents_dominance
    (score : InterfaceCostProfile → Nat) :
    ¬ NatScoreRepresentsDominance score := by
  intro hScore
  rcases Nat.le_total (score widthUnit) (score horizonUnit) with hle | hge
  · have hdom : widthUnit.Dominates horizonUnit :=
      (hScore widthUnit horizonUnit).mp hle
    exact width_horizon_incomparable.1 hdom
  · have hdom : horizonUnit.Dominates widthUnit :=
      (hScore horizonUnit widthUnit).mp hge
    exact width_horizon_incomparable.2 hdom

end InterfaceCostProfile

inductive PriceCalibrationTag where
  | structuralInterfaceQuote
  | widthPrice
  | horizonPrice
  | distinctionLawTradeoff
  | fixedTopUniversalComposabilityPrice
  | realizedRoutePrice
  | liftCoherencePrice
  | protocolPresentationPrice
  | conditioningPrice
  | historicalPurchasePrice
  | realizerMaintenancePrice
  | computationPrice
  | oraclePrice
  | proofPrice
  | interfaceShadowPrice
  deriving Repr, DecidableEq

/-- Scalarization is additional package data with a source receipt. -/
structure ScalarizationPolicy where
  policyId : String
  score : InterfaceCostProfile → Nat
  sourceReceiptId : String

/-- There is no scalar score operation in the quote API without supplying a
policy explicitly. -/
def scalarizedScore
    (policy : ScalarizationPolicy)
    (profile : InterfaceCostProfile) : Nat :=
  policy.score profile

end InterfacePrice
