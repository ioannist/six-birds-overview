import MemoryMonoid.Classification

universe u v

namespace MemoryMonoid

/-- Two interfaces suffice for the universality construction: a current
interface exposing only the declared quotient and a reveal interface exposing
the full predictive state. -/
inductive UniversalityInterface where
  | current
  | reveal
  deriving DecidableEq, Repr

/-- A finite action monoid together with a reached current quotient that every
admitted action preserves. -/
structure FiberPreservingPresentation
    (M : Type u)
    (Q : Type v) where
  current : M → Q
  reached : Function.Surjective current
  actions : TransformationMonoid M
  preserves : ∀ {L}, actions.Mem L → FiberPreserving current L

/-- Raw continuations in the universal realization are precisely the admitted
actions of the presented monoid. -/
abbrev PresentedContinuation
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :=
  {L : Transformation M // D.actions.Mem L}

/-- The current/reveal route package realizing a fiber-preserving monoid.

Histories at both interfaces are the underlying predictive states.  Current
observations expose only `D.current`; reveal observations expose the state
itself.  Every typed continuation is an admitted action. -/
def universalityRoutePackage
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) : RouteTransportContract where
  Interface := UniversalityInterface
  History := fun _ => M
  Continuation := fun _ _ => PresentedContinuation D
  Event := fun _ => Unit
  Observation := Sum Q M
  idCont := ⟨Transformation.identity, D.actions.identity_mem⟩
  compose := fun first second =>
    ⟨Transformation.comp second.1 first.1,
      D.actions.comp_mem first.2 second.2⟩
  push := fun h γ => γ.1 h
  observe := fun {i} h _ =>
    match i with
    | .current => Sum.inl (D.current h)
    | .reveal => Sum.inr h
  push_id := by
    intro i h
    rfl
  push_compose := by
    intro i j k h first second
    rfl

/-- At the current interface, current-event equivalence is exactly equality of
the declared quotient values. -/
theorem universality_currentEquiv_iff
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (x y : M) :
    CurrentEventEquiv
      (universalityRoutePackage D)
      (i := UniversalityInterface.current)
      x y ↔
    D.current x = D.current y := by
  constructor
  · intro h
    have hObs := h Unit.unit
    exact Sum.inl.inj hObs
  · intro hxy e
    cases e
    exact congrArg Sum.inl hxy

/-- The reveal interface and the identity continuation force future-predictive
equivalence at the current interface to be literal equality. -/
theorem universality_futureEquiv_iff_eq
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (x y : M) :
    FuturePredictiveEquiv
      (universalityRoutePackage D)
      (i := UniversalityInterface.current)
      x y ↔
    x = y := by
  constructor
  · intro h
    let idReveal : PresentedContinuation D :=
      ⟨Transformation.identity, D.actions.identity_mem⟩
    have hObs := h (j := UniversalityInterface.reveal) idReveal Unit.unit
    have hTagged : (Sum.inr x : Sum Q M) = Sum.inr y := by
      simpa [universalityRoutePackage, idReveal] using hObs
    exact Sum.inr.inj hTagged
  · intro hxy
    subst y
    exact futurePredictiveEquiv_refl (universalityRoutePackage D) x

/-- Every admitted raw loop in the universal realization is current-trivial,
precisely because the presented action monoid preserves the current quotient. -/
theorem universality_all_loops_currentTrivial
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (loop : PresentedContinuation D) :
    CurrentTrivial
      (universalityRoutePackage D)
      (i := UniversalityInterface.current)
      loop := by
  intro h e
  cases e
  have hp : D.current (loop.1 h) = D.current h :=
    D.preserves loop.2 h
  exact congrArg Sum.inl hp

/-- Canonical embedding of an underlying predictive state into the predictive
quotient of the universal package. -/
def universalityPredictiveEncode
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    M → PredictiveQuotient
      (universalityRoutePackage D)
      UniversalityInterface.current :=
  fun m => Quotient.mk
    (PredictiveSetoid
      (universalityRoutePackage D)
      UniversalityInterface.current)
    m

/-- Decode the predictive quotient back to its underlying state.  This is
well-defined because predictive equivalence is equality in the reveal
construction. -/
def universalityPredictiveDecode
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    PredictiveQuotient
      (universalityRoutePackage D)
      UniversalityInterface.current → M :=
  Quotient.lift
    (fun m => m)
    (fun x y hxy => (universality_futureEquiv_iff_eq D x y).1 hxy)

@[simp] theorem universalityPredictiveDecode_encode
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (m : M) :
    universalityPredictiveDecode D (universalityPredictiveEncode D m) = m := by
  rfl

@[simp] theorem universalityPredictiveEncode_decode
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (m : PredictiveQuotient
      (universalityRoutePackage D)
      UniversalityInterface.current) :
    universalityPredictiveEncode D (universalityPredictiveDecode D m) = m := by
  refine Quotient.inductionOn m ?_
  intro x
  rfl

/-- The predictive quotient of the universal construction is canonically the
presented predictive carrier. -/
def universalityPredictiveEquiv
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    PredictiveQuotient
      (universalityRoutePackage D)
      UniversalityInterface.current ≃ M where
  toFun := universalityPredictiveDecode D
  invFun := universalityPredictiveEncode D
  left_inv := universalityPredictiveEncode_decode D
  right_inv := universalityPredictiveDecode_encode D

/-- Decode the current quotient to the declared current carrier. -/
def universalityCurrentDecode
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    CurrentQuotient
      (universalityRoutePackage D)
      UniversalityInterface.current → Q :=
  Quotient.lift
    D.current
    (fun x y hxy => (universality_currentEquiv_iff D x y).1 hxy)

/-- The decoded current quotient is reached. -/
theorem universalityCurrentDecode_surjective
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    Function.Surjective (universalityCurrentDecode D) := by
  intro q
  rcases D.reached q with ⟨m, rfl⟩
  exact ⟨Quotient.mk
    (CurrentSetoid
      (universalityRoutePackage D)
      UniversalityInterface.current)
    m, rfl⟩

/-- The decoded current quotient is injective. -/
theorem universalityCurrentDecode_injective
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    Function.Injective (universalityCurrentDecode D) := by
  intro a b
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y hab
  apply Quotient.sound
  apply (universality_currentEquiv_iff D x y).2
  exact hab

/-- The current quotient of the universal construction is canonically the
reached declared current carrier. -/
noncomputable def universalityCurrentEquiv
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    CurrentQuotient
      (universalityRoutePackage D)
      UniversalityInterface.current ≃ Q :=
  Equiv.ofBijective
    (universalityCurrentDecode D)
    ⟨universalityCurrentDecode_injective D,
      universalityCurrentDecode_surjective D⟩

/-- On decoded predictive states, the loop action is exactly the originally
presented transformation. -/
theorem universality_action_conjugacy
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (loop : PresentedContinuation D)
    (m : M) :
    universalityPredictiveDecode D
      (predictiveLoopAction
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        loop
        (universalityPredictiveEncode D m)) =
      loop.1 m := by
  rfl

/-- The full semantic memory-action image of the universal package consists
exactly of the actions represented by the presented monoid. -/
theorem universality_fullMemoryAction_iff
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q)
    (L : Transformation
      (PredictiveQuotient
        (universalityRoutePackage D)
        UniversalityInterface.current)) :
    FullMemoryAction
      (universalityRoutePackage D)
      UniversalityInterface.current
      L ↔
    ∃ loop : PresentedContinuation D,
      L = predictiveLoopAction
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        loop := by
  constructor
  · intro hL
    rcases hL with ⟨loop, hCurrent, rfl⟩
    exact ⟨loop, rfl⟩
  · rintro ⟨loop, rfl⟩
    exact ⟨loop, universality_all_loops_currentTrivial D loop, rfl⟩

/-- MM-T9: every reached fiber-preserving transformation monoid has a finite
current/reveal route realization whose current quotient is the declared `Q`,
whose predictive quotient is the declared `M`, and whose semantic memory-action
image is exactly the presented monoid up to the canonical predictive
conjugacy. -/
theorem MM_T9_fiber_preserving_universality
    {M : Type u}
    {Q : Type v}
    (D : FiberPreservingPresentation M Q) :
    (∀ x y,
      CurrentEventEquiv
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        x y ↔
      D.current x = D.current y) ∧
    (∀ x y,
      FuturePredictiveEquiv
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        x y ↔
      x = y) ∧
    (∀ loop : PresentedContinuation D,
      CurrentTrivial
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        loop) ∧
    (∀ L,
      FullMemoryAction
        (universalityRoutePackage D)
        UniversalityInterface.current
        L ↔
      ∃ loop : PresentedContinuation D,
        L = predictiveLoopAction
          (universalityRoutePackage D)
          (i := UniversalityInterface.current)
          loop) := by
  exact ⟨universality_currentEquiv_iff D,
    universality_futureEquiv_iff_eq D,
    universality_all_loops_currentTrivial D,
    universality_fullMemoryAction_iff D⟩

/-- Every transformation monoid on a nonempty carrier is a memory monoid with
one current class.  This is the original singleton-current universality theorem
as a corollary of the fiber-preserving version. -/
noncomputable def singletonCurrentPresentation
    {M : Type u}
    [Nonempty M]
    (S : TransformationMonoid M) :
    FiberPreservingPresentation M Unit where
  current := fun _ => Unit.unit
  reached := by
    intro q
    cases q
    exact ⟨Classical.choice inferInstance, rfl⟩
  actions := S
  preserves := by
    intro L hL m
    rfl

/-- The original singleton-current-quotient universality theorem. -/
theorem MM_T9_singleton_current_universality
    {M : Type u}
    [Nonempty M]
    (S : TransformationMonoid M) :
    let D := singletonCurrentPresentation S
    (∀ x y,
      CurrentEventEquiv
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        x y) ∧
    (∀ x y,
      FuturePredictiveEquiv
        (universalityRoutePackage D)
        (i := UniversalityInterface.current)
        x y ↔ x = y) := by
  let D := singletonCurrentPresentation S
  constructor
  · intro x y
    exact (universality_currentEquiv_iff D x y).2 rfl
  · exact universality_futureEquiv_iff_eq D

end MemoryMonoid
