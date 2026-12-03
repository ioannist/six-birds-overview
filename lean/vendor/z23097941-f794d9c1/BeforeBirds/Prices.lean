import BeforeBirds.Basic

/-!
# Vector-valued prices and the no-scalar order boundary

A price is a nine-coordinate profile.  Lower coordinates are cheaper.  The
componentwise order is intentionally partial: incomparable routes are part of
the theory, not an implementation defect.
-/
namespace BeforeBirds

structure PriceProfile where
  assumptions : Nat := 0
  sourceAccess : Nat := 0
  interfaceCost : Nat := 0
  apparatusCost : Nat := 0
  computation : Nat := 0
  auditCost : Nat := 0
  maintenance : Nat := 0
  observerCost : Nat := 0
  residualDebt : Nat := 0
  deriving Repr, DecidableEq, BEq

namespace PriceProfile

def zero : PriceProfile where
  assumptions := 0
  sourceAccess := 0
  interfaceCost := 0
  apparatusCost := 0
  computation := 0
  auditCost := 0
  maintenance := 0
  observerCost := 0
  residualDebt := 0

def add (a b : PriceProfile) : PriceProfile where
  assumptions := a.assumptions + b.assumptions
  sourceAccess := a.sourceAccess + b.sourceAccess
  interfaceCost := a.interfaceCost + b.interfaceCost
  apparatusCost := a.apparatusCost + b.apparatusCost
  computation := a.computation + b.computation
  auditCost := a.auditCost + b.auditCost
  maintenance := a.maintenance + b.maintenance
  observerCost := a.observerCost + b.observerCost
  residualDebt := a.residualDebt + b.residualDebt

def IsZero (price : PriceProfile) : Prop :=
  price = zero

def IsPositive (price : PriceProfile) : Prop :=
  price ≠ zero

/-- `a` dominates `b` when `a` is no more expensive in every coordinate. -/
def Dominates (a b : PriceProfile) : Prop :=
  a.assumptions ≤ b.assumptions ∧
  a.sourceAccess ≤ b.sourceAccess ∧
  a.interfaceCost ≤ b.interfaceCost ∧
  a.apparatusCost ≤ b.apparatusCost ∧
  a.computation ≤ b.computation ∧
  a.auditCost ≤ b.auditCost ∧
  a.maintenance ≤ b.maintenance ∧
  a.observerCost ≤ b.observerCost ∧
  a.residualDebt ≤ b.residualDebt

def StrictlyDominates (a b : PriceProfile) : Prop :=
  Dominates a b ∧ a ≠ b

def Incomparable (a b : PriceProfile) : Prop :=
  ¬ Dominates a b ∧ ¬ Dominates b a

instance (a b : PriceProfile) : Decidable (Dominates a b) := by
  unfold Dominates
  infer_instance

instance (a b : PriceProfile) : Decidable (StrictlyDominates a b) := by
  unfold StrictlyDominates
  infer_instance

instance (a b : PriceProfile) : Decidable (Incomparable a b) := by
  unfold Incomparable
  infer_instance

@[simp] theorem zero_isZero : IsZero zero := rfl

theorem not_isZero_iff_isPositive (price : PriceProfile) :
    ¬ IsZero price ↔ IsPositive price := by
  rfl

@[simp] theorem add_zero (a : PriceProfile) : add a zero = a := by
  cases a
  simp [add, zero]

@[simp] theorem zero_add (a : PriceProfile) : add zero a = a := by
  cases a
  simp [add, zero]

theorem add_assoc (a b c : PriceProfile) :
    add (add a b) c = add a (add b c) := by
  cases a
  cases b
  cases c
  simp [add, Nat.add_assoc]

theorem add_comm (a b : PriceProfile) : add a b = add b a := by
  cases a
  cases b
  simp [add, Nat.add_comm]

theorem dominates_refl (a : PriceProfile) : Dominates a a := by
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem dominates_trans {a b c : PriceProfile}
    (hab : Dominates a b) (hbc : Dominates b c) : Dominates a c := by
  rcases hab with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hbc with ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
  exact ⟨Nat.le_trans h1 k1, Nat.le_trans h2 k2, Nat.le_trans h3 k3,
    Nat.le_trans h4 k4, Nat.le_trans h5 k5, Nat.le_trans h6 k6,
    Nat.le_trans h7 k7, Nat.le_trans h8 k8, Nat.le_trans h9 k9⟩

theorem dominates_antisymm {a b : PriceProfile}
    (hab : Dominates a b) (hba : Dominates b a) : a = b := by
  cases a with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    cases b with
    | mk b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
      rcases hab with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rcases hba with ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
      have e1 : a1 = b1 := Nat.le_antisymm h1 k1
      have e2 : a2 = b2 := Nat.le_antisymm h2 k2
      have e3 : a3 = b3 := Nat.le_antisymm h3 k3
      have e4 : a4 = b4 := Nat.le_antisymm h4 k4
      have e5 : a5 = b5 := Nat.le_antisymm h5 k5
      have e6 : a6 = b6 := Nat.le_antisymm h6 k6
      have e7 : a7 = b7 := Nat.le_antisymm h7 k7
      have e8 : a8 = b8 := Nat.le_antisymm h8 k8
      have e9 : a9 = b9 := Nat.le_antisymm h9 k9
      cases e1
      cases e2
      cases e3
      cases e4
      cases e5
      cases e6
      cases e7
      cases e8
      cases e9
      rfl

theorem strictlyDominates_irrefl (a : PriceProfile) :
    ¬ StrictlyDominates a a := by
  intro h
  exact h.2 rfl

theorem strictlyDominates_trans {a b c : PriceProfile}
    (hab : StrictlyDominates a b)
    (hbc : StrictlyDominates b c) : StrictlyDominates a c := by
  refine ⟨dominates_trans hab.1 hbc.1, ?_⟩
  intro hac
  apply hab.2
  have hba : Dominates b a := by
    rw [hac]
    exact hbc.1
  exact dominates_antisymm hab.1 hba

theorem zero_dominates (a : PriceProfile) : Dominates zero a := by
  exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem add_mono {a b c d : PriceProfile}
    (hab : Dominates a b) (hcd : Dominates c d) :
    Dominates (add a c) (add b d) := by
  rcases hab with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hcd with ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
  exact ⟨Nat.add_le_add h1 k1, Nat.add_le_add h2 k2,
    Nat.add_le_add h3 k3, Nat.add_le_add h4 k4,
    Nat.add_le_add h5 k5, Nat.add_le_add h6 k6,
    Nat.add_le_add h7 k7, Nat.add_le_add h8 k8,
    Nat.add_le_add h9 k9⟩

theorem add_right_mono {a b : PriceProfile} (c : PriceProfile)
    (hab : Dominates a b) : Dominates (add a c) (add b c) :=
  add_mono hab (dominates_refl c)

theorem add_left_mono (a : PriceProfile) {b c : PriceProfile}
    (hbc : Dominates b c) : Dominates (add a b) (add a c) :=
  add_mono (dominates_refl a) hbc

/-- A deliberately noncanonical scalar summary, used only as a falsifier. -/
def simpleTotal (price : PriceProfile) : Nat :=
  price.assumptions + price.sourceAccess + price.interfaceCost +
  price.apparatusCost + price.computation + price.auditCost +
  price.maintenance + price.observerCost + price.residualDebt

/-- The ordinary weighted-sum scalarization used in finite cost ledgers. -/
def weightedTotal (weights price : PriceProfile) : Nat :=
  weights.assumptions * price.assumptions +
  weights.sourceAccess * price.sourceAccess +
  weights.interfaceCost * price.interfaceCost +
  weights.apparatusCost * price.apparatusCost +
  weights.computation * price.computation +
  weights.auditCost * price.auditCost +
  weights.maintenance * price.maintenance +
  weights.observerCost * price.observerCost +
  weights.residualDebt * price.residualDebt

/-- A one-unit source-access price. -/
def sourceUnit : PriceProfile where
  sourceAccess := 1

/-- A one-unit interface price. -/
def interfaceUnit : PriceProfile where
  interfaceCost := 1

/-- A one-unit observer price. -/
def observerUnit : PriceProfile where
  observerCost := 1

/-- A one-unit residual-debt price. -/
def residualUnit : PriceProfile where
  residualDebt := 1

theorem interface_residual_incomparable :
    Incomparable interfaceUnit residualUnit := by
  decide

theorem source_observer_incomparable :
    Incomparable sourceUnit observerUnit := by
  decide

@[simp] theorem source_observer_same_simpleTotal :
    simpleTotal sourceUnit = simpleTotal observerUnit := by
  rfl

/-- Exact representation of componentwise dominance by one natural-number
score.  BBR-T6 proves this is impossible. -/
def NatScoreRepresentsDominance (score : PriceProfile → Nat) : Prop :=
  ∀ a b, score a ≤ score b ↔ Dominates a b

/-- No scalar order on natural numbers can preserve and reflect the full
componentwise price order.  The proof uses two incomparable unit profiles and
totality of the scalar order. -/
theorem no_nat_score_represents_dominance (score : PriceProfile → Nat) :
    ¬ NatScoreRepresentsDominance score := by
  intro hScore
  rcases Nat.le_total (score interfaceUnit) (score residualUnit) with hle | hge
  · have hdom : Dominates interfaceUnit residualUnit :=
      (hScore interfaceUnit residualUnit).mp hle
    exact interface_residual_incomparable.1 hdom
  · have hdom : Dominates residualUnit interfaceUnit :=
      (hScore residualUnit interfaceUnit).mp hge
    exact interface_residual_incomparable.2 hdom

/-- Generic exact-determination predicate. -/
def DeterminedBy {T A B : Type} (input : T → A) (output : T → B) : Prop :=
  ∃ rate : A → B, ∀ t, output t = rate (input t)

/-- A collision in the proposed input refutes exact determination. -/
theorem not_determinedBy_of_collision {T A B : Type}
    (input : T → A) (output : T → B) (a b : T)
    (hInput : input a = input b) (hOutput : output a ≠ output b) :
    ¬ DeterminedBy input output := by
  rintro ⟨rate, hRate⟩
  apply hOutput
  calc
    output a = rate (input a) := hRate a
    _ = rate (input b) := by rw [hInput]
    _ = output b := (hRate b).symm

/-- No fixed natural linear weighting can faithfully encode the complete
nine-coordinate profile.  Arbitrary Gödel-style codings are outside scope. -/
theorem weightedTotal_not_injective (weights : PriceProfile) :
    ¬ Function.Injective (weightedTotal weights) := by
  intro hInjective
  by_cases hAssumption : weights.assumptions = 0
  · have hEqual : weightedTotal weights { assumptions := 1 } =
        weightedTotal weights zero := by
      simp [weightedTotal, zero, hAssumption]
    have hProfiles := hInjective hEqual
    have hCoordinate := congrArg PriceProfile.assumptions hProfiles
    have hOneZero : (1 : Nat) = 0 := by simpa [zero] using hCoordinate
    exact (by decide : (1 : Nat) ≠ 0) hOneZero
  · by_cases hSource : weights.sourceAccess = 0
    · have hEqual : weightedTotal weights { sourceAccess := 1 } =
          weightedTotal weights zero := by
        simp [weightedTotal, zero, hSource]
      have hProfiles := hInjective hEqual
      have hCoordinate := congrArg PriceProfile.sourceAccess hProfiles
      have hOneZero : (1 : Nat) = 0 := by simpa [zero] using hCoordinate
      exact (by decide : (1 : Nat) ≠ 0) hOneZero
    · let first : PriceProfile := { assumptions := weights.sourceAccess }
      let second : PriceProfile := { sourceAccess := weights.assumptions }
      have hEqual : weightedTotal weights first = weightedTotal weights second := by
        simp [weightedTotal, first, second, Nat.mul_comm]
      have hProfiles := hInjective hEqual
      have hCoordinate := congrArg PriceProfile.assumptions hProfiles
      have hSourceZero : weights.sourceAccess = 0 := by
        simpa [first, second] using hCoordinate
      exact hSource hSourceZero

/-- BBR-T6's order-theoretic core.  A scalar may encode a vector, but scalar
order cannot be an exact representation of the componentwise purchase order. -/
theorem BBR_T6_no_scalar_exchange_order (score : PriceProfile → Nat) :
    ¬ NatScoreRepresentsDominance score :=
  no_nat_score_represents_dominance score

end PriceProfile
end BeforeBirds
