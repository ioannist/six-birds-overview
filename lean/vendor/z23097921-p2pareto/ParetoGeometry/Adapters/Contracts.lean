import ParetoGeometry.Model

namespace ParetoGeometry.Adapters
universe u v w z

/-- An actual cost map with an order theorem; no native currencies are merged. -/
structure CostOrderAdapter (C : Type u) (D : Type v)
    (OC : CostOrder C) (OD : CostOrder D) where
  map : C → D
  preserves : ∀ {a b}, OC.le a b → OD.le (map a) (map b)

structure FaithfulCostAdapter (C : Type u) (D : Type v)
    (OC : CostOrder C) (OD : CostOrder D)
    extends CostOrderAdapter C D OC OD where
  reflects : ∀ {a b}, OD.le (map a) (map b) → OC.le a b

/-- Direct input conditions for a later candidate transport proof. -/
structure CandidateTransport (A : Type u) (B : Type v) (C : Type w) (D : Type z)
    (src : CandidateContext A C) (dst : CandidateContext B D) where
  map : A → B
  valid : ∀ a, src.valid a → dst.valid (map a)
  defined : ∀ a, src.defined a → dst.defined (map a)
  goal : ∀ a, src.valid a → src.goal a → dst.goal (map a)

/-- Native profile bindings are built in Phase 1 against the retained sources.
These sizes are coordinate declarations only, not upstream type coercions. -/
abbrev HistoricalCoordinates := NatProfile 9
abbrev StructuralCoordinates := NatProfile 8
abbrev OperationalCoordinates := NatProfile 10

end ParetoGeometry.Adapters
