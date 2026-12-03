import MemoryMonoid.Basic
import HolonomyMemory.Asymmetry

universe u v w x y

namespace MemoryMonoid

/-- Project-facing name for the canonical indexed route-transport core. -/
abbrev RouteTransportContract := HolonomyMemory.RouteTransportCore

/-- Project-facing name for canonical current-event equivalence. -/
abbrev CurrentEventEquiv
    (T : RouteTransportContract)
    {i : T.Interface}
    (h h' : T.History i) : Prop :=
  HolonomyMemory.CurrentEventEquiv T h h'

/-- Project-facing name for canonical future-predictive equivalence. -/
abbrev FuturePredictiveEquiv
    (T : RouteTransportContract)
    {i : T.Interface}
    (h h' : T.History i) : Prop :=
  HolonomyMemory.FuturePredictiveEquiv T h h'

/-- Project-facing name for the canonical future-predictive setoid. -/
abbrev PredictiveSetoid
    (T : RouteTransportContract)
    (i : T.Interface) : Setoid (T.History i) :=
  HolonomyMemory.PredictiveSetoid T i

/-- Project-facing name for the canonical current-event setoid. -/
abbrev CurrentSetoid
    (T : RouteTransportContract)
    (i : T.Interface) : Setoid (T.History i) :=
  HolonomyMemory.CurrentSetoid T i

/-- Project-facing name for the canonical predictive quotient. -/
abbrev PredictiveQuotient
    (T : RouteTransportContract)
    (i : T.Interface) :=
  HolonomyMemory.PredictiveQuotient T i

/-- Project-facing name for the canonical current quotient. -/
abbrev CurrentQuotient
    (T : RouteTransportContract)
    (i : T.Interface) :=
  HolonomyMemory.CurrentQuotient T i

/-- Project-facing name for canonical predictive transport. -/
abbrev predictiveTransport
    (T : RouteTransportContract)
    {i j : T.Interface}
    (gamma : T.Continuation i j) :
    PredictiveQuotient T i -> PredictiveQuotient T j :=
  HolonomyMemory.predictiveTransport T gamma

/-- Project-facing name for the canonical predictive-to-current comparison. -/
abbrev predictiveToCurrent
    (T : RouteTransportContract)
    {i : T.Interface} :
    PredictiveQuotient T i -> CurrentQuotient T i :=
  HolonomyMemory.predictiveToCurrent T

/-- Project-facing name for the canonical predictive action of an endoloop. -/
abbrev predictiveLoopAction
    (T : RouteTransportContract)
    {i : T.Interface}
    (loop : T.Continuation i i) :
    Transformation (PredictiveQuotient T i) :=
  HolonomyMemory.predictiveLoopAction T loop

/-- Project-facing name for canonical representative-level current triviality. -/
abbrev CurrentTrivial
    (T : RouteTransportContract)
    {i : T.Interface}
    (loop : T.Continuation i i) : Prop :=
  HolonomyMemory.CurrentLoopTrivial T i loop

end MemoryMonoid
