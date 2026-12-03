import ParetoGeometry.Candidates

namespace ParetoGeometry
universe u v w x

/-- Data signature only. Phase 2 constructs paths and the simulation checker. -/
structure FiniteGuardedSystem (S : Type u) (C : Type v)
    (Obs : Type w) (Event : Type x) where
  states : FiniteEnumeration S
  Edge : S → S → Type
  edges : ∀ s t, FiniteEnumeration (Edge s t)
  edgeCost : ∀ {s t}, Edge s t → C
  edgeEvents : ∀ {s t}, Edge s t → List Event
  goal : S → Prop
  readout : S → Obs

/-- The algorithm must not treat this projection as future sufficient by name. -/
structure PublicProjection (S : Type u) (Q : Type v) where
  read : S → Q

/-- A declared terminal comparison, not full-state identity. -/
def PreservesTerminal (goal : S → Prop) (obs : S → Q) (s t : S) : Prop :=
  goal s → goal t ∧ obs s = obs t

end ParetoGeometry
