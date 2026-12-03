import MemoryMonoid.ActionCore

namespace MemoryMonoid

universe u v w x y

@[simp] theorem currentTrivial_id
    (T : RouteTransportContract)
    {i : T.Interface} :
    CurrentTrivial T (i := i) T.idCont := by
  intro h e
  simp only [T.push_id]

/-- Current-trivial raw loops are closed under chronological composition. -/
theorem CurrentTrivial.compose
    (T : RouteTransportContract)
    {i : T.Interface}
    {first second : T.Continuation i i}
    (hFirst : CurrentTrivial T first)
    (hSecond : CurrentTrivial T second) :
    CurrentTrivial T (T.compose first second) := by
  intro h e
  calc
    T.observe (T.push h (T.compose first second)) e =
        T.observe (T.push (T.push h first) second) e := by
          rw [T.push_compose]
    _ = T.observe (T.push h first) e := hSecond (T.push h first) e
    _ = T.observe h e := hFirst h e

/-- Semantic route actions: the image of all raw endoloop actions. -/
def FullRouteAction
    (T : RouteTransportContract)
    (i : T.Interface)
    (L : Transformation (PredictiveQuotient T i)) : Prop :=
  ∃ loop : T.Continuation i i,
    L = predictiveLoopAction T loop

/-- Semantic memory actions: the image of current-trivial raw endoloops. -/
def FullMemoryAction
    (T : RouteTransportContract)
    (i : T.Interface)
    (L : Transformation (PredictiveQuotient T i)) : Prop :=
  ∃ loop : T.Continuation i i,
    CurrentTrivial T loop ∧
    L = predictiveLoopAction T loop

@[simp] theorem fullRouteAction_identity
    (T : RouteTransportContract)
    (i : T.Interface) :
    FullRouteAction T i Transformation.identity := by
  refine ⟨T.idCont, ?_⟩
  exact (predictiveLoopAction_id T).symm

theorem FullRouteAction.comp
    (T : RouteTransportContract)
    {i : T.Interface}
    {before after : Transformation (PredictiveQuotient T i)}
    (hBefore : FullRouteAction T i before)
    (hAfter : FullRouteAction T i after) :
    FullRouteAction T i (Transformation.comp after before) := by
  rcases hBefore with ⟨first, rfl⟩
  rcases hAfter with ⟨second, rfl⟩
  refine ⟨T.compose first second, ?_⟩
  exact (predictiveLoopAction_compose T first second).symm

@[simp] theorem fullMemoryAction_identity
    (T : RouteTransportContract)
    (i : T.Interface) :
    FullMemoryAction T i Transformation.identity := by
  refine ⟨T.idCont, currentTrivial_id T, ?_⟩
  exact (predictiveLoopAction_id T).symm

theorem FullMemoryAction.comp
    (T : RouteTransportContract)
    {i : T.Interface}
    {before after : Transformation (PredictiveQuotient T i)}
    (hBefore : FullMemoryAction T i before)
    (hAfter : FullMemoryAction T i after) :
    FullMemoryAction T i (Transformation.comp after before) := by
  rcases hBefore with ⟨first, hFirst, rfl⟩
  rcases hAfter with ⟨second, hSecond, rfl⟩
  refine ⟨T.compose first second, CurrentTrivial.compose T hFirst hSecond, ?_⟩
  exact (predictiveLoopAction_compose T first second).symm

/-- The full semantic route action image, packaged as a transformation monoid. -/
def fullRouteMonoid
    (T : RouteTransportContract)
    (i : T.Interface) :
    TransformationMonoid (PredictiveQuotient T i) where
  Mem := FullRouteAction T i
  identity_mem := fullRouteAction_identity T i
  comp_mem := by
    intro before after hBefore hAfter
    exact FullRouteAction.comp T hBefore hAfter

/-- The full semantic memory action image, packaged as a transformation monoid. -/
def fullMemoryMonoid
    (T : RouteTransportContract)
    (i : T.Interface) :
    TransformationMonoid (PredictiveQuotient T i) where
  Mem := FullMemoryAction T i
  identity_mem := fullMemoryAction_identity T i
  comp_mem := by
    intro before after hBefore hAfter
    exact FullMemoryAction.comp T hBefore hAfter

/-- A current-trivial loop fixes the current quotient after acting on every
predictive class. -/
theorem predictiveToCurrent_loopAction_eq
    (T : RouteTransportContract)
    {i : T.Interface}
    {loop : T.Continuation i i}
    (hCurrent : CurrentTrivial T loop)
    (m : PredictiveQuotient T i) :
    predictiveToCurrent T (predictiveLoopAction T loop m) =
      predictiveToCurrent T m := by
  exact HolonomyMemory.predictiveToCurrent_eq_of_currentLoopTrivial
    T loop hCurrent m

/-- MM-T0: the semantic action image is a genuine transformation monoid even
though no independent raw-continuation monoid law is assumed. -/
theorem MM_T0_semantic_action_monoid_normal_form
    (T : RouteTransportContract)
    (i : T.Interface) :
    (predictiveLoopAction T (i := i) T.idCont = Transformation.identity) ∧
    (∀ first second : T.Continuation i i,
      predictiveLoopAction T (T.compose first second) =
        Transformation.comp
          (predictiveLoopAction T second)
          (predictiveLoopAction T first)) ∧
    CurrentTrivial T (i := i) T.idCont ∧
    (∀ first second : T.Continuation i i,
      CurrentTrivial T first →
      CurrentTrivial T second →
      CurrentTrivial T (T.compose first second)) := by
  refine ⟨predictiveLoopAction_id T, ?_, currentTrivial_id T, ?_⟩
  · intro first second
    exact predictiveLoopAction_compose T first second
  · intro first second hFirst hSecond
    exact CurrentTrivial.compose T hFirst hSecond

end MemoryMonoid
