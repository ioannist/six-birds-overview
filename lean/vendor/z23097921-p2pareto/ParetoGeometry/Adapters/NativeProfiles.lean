import ParetoGeometry.Front.Transport
import ParetoGeometry.Adapters.Contracts
import BeforeBirds.Prices
import InterfacePrice.CostProfile
import ResourceAccessibility.Basic

/-! Actual source-type adapters, not new records merely copying axis labels.
All upstream bytes and module routing are in manifests/active_upstream.json. -/
universe u v w

namespace ParetoGeometry.Adapters

structure NativeProfileIso (C : Type u) (O : CostOrder C) (n : Nat) where
  toCoordinates : C → NatProfile n
  fromCoordinates : NatProfile n → C
  left_inv : ∀ c, fromCoordinates (toCoordinates c) = c
  right_inv : ∀ v, toCoordinates (fromCoordinates v) = v
  le_iff : ∀ a b, O.le a b ↔ (natProfileOrder n).le (toCoordinates a) (toCoordinates b)

def historicalCoordinates (p : BeforeBirds.PriceProfile) : NatProfile 9 := fun i =>
  match i.val with
  | 0 => p.assumptions
  | 1 => p.sourceAccess
  | 2 => p.interfaceCost
  | 3 => p.apparatusCost
  | 4 => p.computation
  | 5 => p.auditCost
  | 6 => p.maintenance
  | 7 => p.observerCost
  | _ => p.residualDebt

def historicalFromCoordinates (v : NatProfile 9) : BeforeBirds.PriceProfile where
  assumptions := v ⟨0,by decide⟩
  sourceAccess := v ⟨1,by decide⟩
  interfaceCost := v ⟨2,by decide⟩
  apparatusCost := v ⟨3,by decide⟩
  computation := v ⟨4,by decide⟩
  auditCost := v ⟨5,by decide⟩
  maintenance := v ⟨6,by decide⟩
  observerCost := v ⟨7,by decide⟩
  residualDebt := v ⟨8,by decide⟩

theorem historical_roundtrip (p : BeforeBirds.PriceProfile) :
    historicalFromCoordinates (historicalCoordinates p) = p := by cases p; rfl

theorem historical_coordinates_roundtrip (v : NatProfile 9) :
    historicalCoordinates (historicalFromCoordinates v) = v := by
  funext i
  rcases i with ⟨j,hj⟩
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 <;> subst j <;> rfl

theorem historical_le_iff (a b : BeforeBirds.PriceProfile) :
    BeforeBirds.PriceProfile.Dominates a b ↔ (natProfileOrder 9).le (historicalCoordinates a) (historicalCoordinates b) := by
  constructor
  · intro h
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    intro i
    rcases i with ⟨j,hj⟩
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hc with e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8
    · subst j; exact h0
    · subst j; exact h1
    · subst j; exact h2
    · subst j; exact h3
    · subst j; exact h4
    · subst j; exact h5
    · subst j; exact h6
    · subst j; exact h7
    · subst j; exact h8
  · intro h
    exact ⟨by simpa [historicalCoordinates] using h ⟨0,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨1,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨2,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨3,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨4,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨5,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨6,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨7,by decide⟩,
      by simpa [historicalCoordinates] using h ⟨8,by decide⟩⟩

def historicalOrder : CostOrder BeforeBirds.PriceProfile where
  le := BeforeBirds.PriceProfile.Dominates
  refl := BeforeBirds.PriceProfile.dominates_refl
  trans := BeforeBirds.PriceProfile.dominates_trans
  antisymm := BeforeBirds.PriceProfile.dominates_antisymm

def historicalIso : NativeProfileIso BeforeBirds.PriceProfile historicalOrder 9 where
  toCoordinates := historicalCoordinates
  fromCoordinates := historicalFromCoordinates
  left_inv := historical_roundtrip
  right_inv := historical_coordinates_roundtrip
  le_iff := historical_le_iff

def operationalCoordinates (p : ResourceAccessibility.ResourceProfile) : NatProfile 10 := fun i =>
  match i.val with
  | 0 => p.descriptionSize
  | 1 => p.onlineTime
  | 2 => p.workspace
  | 3 => p.inputQueries
  | 4 => p.oracleQueries
  | 5 => p.setupTime
  | 6 => p.storage
  | 7 => p.verificationTime
  | 8 => p.maintenance
  | _ => p.protocolRounds

def operationalFromCoordinates (v : NatProfile 10) : ResourceAccessibility.ResourceProfile where
  descriptionSize := v ⟨0,by decide⟩
  onlineTime := v ⟨1,by decide⟩
  workspace := v ⟨2,by decide⟩
  inputQueries := v ⟨3,by decide⟩
  oracleQueries := v ⟨4,by decide⟩
  setupTime := v ⟨5,by decide⟩
  storage := v ⟨6,by decide⟩
  verificationTime := v ⟨7,by decide⟩
  maintenance := v ⟨8,by decide⟩
  protocolRounds := v ⟨9,by decide⟩

theorem operational_roundtrip (p : ResourceAccessibility.ResourceProfile) :
    operationalFromCoordinates (operationalCoordinates p) = p := by cases p; rfl

theorem operational_coordinates_roundtrip (v : NatProfile 10) :
    operationalCoordinates (operationalFromCoordinates v) = v := by
  funext i
  rcases i with ⟨j,hj⟩
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 <;> subst j <;> rfl

theorem operational_le_iff (a b : ResourceAccessibility.ResourceProfile) :
    ResourceAccessibility.ResourceProfile.le a b ↔ (natProfileOrder 10).le (operationalCoordinates a) (operationalCoordinates b) := by
  constructor
  · intro h
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    intro i
    rcases i with ⟨j,hj⟩
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases hc with e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9
    · subst j; exact h0
    · subst j; exact h1
    · subst j; exact h2
    · subst j; exact h3
    · subst j; exact h4
    · subst j; exact h5
    · subst j; exact h6
    · subst j; exact h7
    · subst j; exact h8
    · subst j; exact h9
  · intro h
    exact ⟨by simpa [operationalCoordinates] using h ⟨0,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨1,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨2,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨3,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨4,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨5,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨6,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨7,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨8,by decide⟩,
      by simpa [operationalCoordinates] using h ⟨9,by decide⟩⟩

def operationalOrder : CostOrder ResourceAccessibility.ResourceProfile where
  le := ResourceAccessibility.ResourceProfile.le
  refl := ResourceAccessibility.ResourceProfile.le_refl
  trans := ResourceAccessibility.ResourceProfile.le_trans
  antisymm := by
    intro a b hab hba
    have h : operationalCoordinates a = operationalCoordinates b :=
      (natProfileOrder 10).antisymm ((operational_le_iff a b).1 hab)
        ((operational_le_iff b a).1 hba)
    calc
      a = operationalFromCoordinates (operationalCoordinates a) := (operational_roundtrip a).symm
      _ = operationalFromCoordinates (operationalCoordinates b) := congrArg operationalFromCoordinates h
      _ = b := operational_roundtrip b

def operationalIso : NativeProfileIso ResourceAccessibility.ResourceProfile operationalOrder 10 where
  toCoordinates := operationalCoordinates
  fromCoordinates := operationalFromCoordinates
  left_inv := operational_roundtrip
  right_inv := operational_coordinates_roundtrip
  le_iff := operational_le_iff

def structuralAxis (i : Fin 8) : InterfacePrice.InterfaceCostAxis :=
  match i.val with
  | 0 => .finalReachedWidth
  | 1 => .observationHorizon
  | 2 => .distinctionLoss
  | 3 => .residualDebt
  | 4 => .liftCoherenceBurden
  | 5 => .coverageBurden
  | 6 => .conditioningBurden
  | _ => .protocolRounds

def structuralIndex : InterfacePrice.InterfaceCostAxis → Fin 8
  | .finalReachedWidth => ⟨0,by decide⟩
  | .observationHorizon => ⟨1,by decide⟩
  | .distinctionLoss => ⟨2,by decide⟩
  | .residualDebt => ⟨3,by decide⟩
  | .liftCoherenceBurden => ⟨4,by decide⟩
  | .coverageBurden => ⟨5,by decide⟩
  | .conditioningBurden => ⟨6,by decide⟩
  | .protocolRounds => ⟨7,by decide⟩

def structuralCoordinates (p : InterfacePrice.InterfaceCostProfile) : NatProfile 8 :=
  fun i => p (structuralAxis i)
def structuralFromCoordinates (v : NatProfile 8) : InterfacePrice.InterfaceCostProfile :=
  fun a => v (structuralIndex a)
theorem structural_roundtrip (p : InterfacePrice.InterfaceCostProfile) :
    structuralFromCoordinates (structuralCoordinates p) = p := by
  funext a; cases a <;> rfl
theorem structural_coordinates_roundtrip (v : NatProfile 8) :
    structuralCoordinates (structuralFromCoordinates v) = v := by
  funext i
  rcases i with ⟨j,hj⟩
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with h | h | h | h | h | h | h | h <;> subst j <;> rfl

def structuralOrder : CostOrder InterfacePrice.InterfaceCostProfile where
  le := InterfacePrice.InterfaceCostProfile.Dominates
  refl := InterfacePrice.InterfaceCostProfile.dominates_refl
  trans := InterfacePrice.InterfaceCostProfile.dominates_trans
  antisymm := InterfacePrice.InterfaceCostProfile.dominates_antisymm

theorem structural_le_iff (a b : InterfacePrice.InterfaceCostProfile) :
    structuralOrder.le a b ↔ (natProfileOrder 8).le (structuralCoordinates a) (structuralCoordinates b) := by
  constructor
  · intro h i; exact h (structuralAxis i)
  · intro h axis
    cases axis <;>
      first | exact h ⟨0,by decide⟩ | exact h ⟨1,by decide⟩ | exact h ⟨2,by decide⟩ |
        exact h ⟨3,by decide⟩ | exact h ⟨4,by decide⟩ | exact h ⟨5,by decide⟩ |
        exact h ⟨6,by decide⟩ | exact h ⟨7,by decide⟩

def structuralIso : NativeProfileIso InterfacePrice.InterfaceCostProfile structuralOrder 8 where
  toCoordinates := structuralCoordinates
  fromCoordinates := structuralFromCoordinates
  left_inv := structural_roundtrip
  right_inv := structural_coordinates_roundtrip
  le_iff := structural_le_iff

theorem structural_strict_iff (a b : InterfacePrice.InterfaceCostProfile) :
    structuralOrder.Strict a b ↔ a.StrictlyDominates b :=
  structuralOrder.strict_iff_le_ne a b

/-- The generic adapter preserves both directions of comparison and reconstructs
all axes; it never converts historical units into structural/operational ones. -/
theorem PG_T0_adapters :
    (∀ a b, historicalOrder.le a b ↔ (natProfileOrder 9).le
      (historicalIso.toCoordinates a) (historicalIso.toCoordinates b)) ∧
    (∀ a b, structuralOrder.le a b ↔ (natProfileOrder 8).le
      (structuralIso.toCoordinates a) (structuralIso.toCoordinates b)) ∧
    (∀ a b, operationalOrder.le a b ↔ (natProfileOrder 10).le
      (operationalIso.toCoordinates a) (operationalIso.toCoordinates b)) :=
  ⟨historicalIso.le_iff,structuralIso.le_iff,operationalIso.le_iff⟩

namespace NativeProfileIso
variable {A : Type u} {C : Type v} {O : CostOrder C} {n : Nat}
def context (e : NativeProfileIso C O n) (D : CandidateContext A C) :
    CandidateContext A (NatProfile n) :=
  { valid := D.valid, defined := D.defined, goal := D.goal,
    cost := fun a => e.toCoordinates (D.cost a) }

theorem strict_iff (e : NativeProfileIso C O n) (a b : C) :
    O.Strict a b ↔ (natProfileOrder n).Strict (e.toCoordinates a) (e.toCoordinates b) := by
  simp only [CostOrder.Strict,← e.le_iff]

theorem efficient_iff (e : NativeProfileIso C O n) (D : CandidateContext A C)
    (xs : List A) (a : A) : Front.Efficient O D xs a ↔
      Front.Efficient (natProfileOrder n) (e.context D) xs a := by
  constructor
  · intro ha
    exact ⟨ha.mem,ha.feasible,fun b hb hf hd =>
      ha.undominated b hb hf ((e.strict_iff _ _).2 hd)⟩
  · intro ha
    exact ⟨ha.mem,ha.feasible,fun b hb hf hd =>
      ha.undominated b hb hf ((e.strict_iff _ _).1 hd)⟩

theorem budget_iff (e : NativeProfileIso C O n) (D : CandidateContext A C)
    (xs : List A) (beta : C) : Front.Budgets O D xs beta ↔
      Front.Budgets (natProfileOrder n) (e.context D) xs (e.toCoordinates beta) := by
  constructor
  · rintro ⟨a,ha,hc⟩; exact ⟨a,ha,(e.le_iff _ _).1 hc⟩
  · rintro ⟨a,ha,hc⟩; exact ⟨a,ha,(e.le_iff _ _).2 hc⟩
end NativeProfileIso
end ParetoGeometry.Adapters
