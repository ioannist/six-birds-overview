import MemoryMonoid.Adapters.HolonomyMemory

universe u v w x y

namespace MemoryMonoid

theorem currentEventEquiv_refl
    (T : RouteTransportContract)
    {i : T.Interface}
    (h : T.History i) :
    CurrentEventEquiv T h h := by
  exact HolonomyMemory.currentEventEquiv_refl T h

theorem currentEventEquiv_symm
    (T : RouteTransportContract)
    {i : T.Interface}
    {h h' : T.History i}
    (hEq : CurrentEventEquiv T h h') :
    CurrentEventEquiv T h' h := by
  exact HolonomyMemory.currentEventEquiv_symm T hEq

theorem currentEventEquiv_trans
    (T : RouteTransportContract)
    {i : T.Interface}
    {h h' h'' : T.History i}
    (h₁ : CurrentEventEquiv T h h')
    (h₂ : CurrentEventEquiv T h' h'') :
    CurrentEventEquiv T h h'' := by
  exact HolonomyMemory.currentEventEquiv_trans T h₁ h₂

theorem futurePredictiveEquiv_refl
    (T : RouteTransportContract)
    {i : T.Interface}
    (h : T.History i) :
    FuturePredictiveEquiv T h h := by
  exact HolonomyMemory.futurePredictiveEquiv_refl T h

theorem futurePredictiveEquiv_symm
    (T : RouteTransportContract)
    {i : T.Interface}
    {h h' : T.History i}
    (hEq : FuturePredictiveEquiv T h h') :
    FuturePredictiveEquiv T h' h := by
  exact HolonomyMemory.futurePredictiveEquiv_symm T hEq

theorem futurePredictiveEquiv_trans
    (T : RouteTransportContract)
    {i : T.Interface}
    {h h' h'' : T.History i}
    (h₁ : FuturePredictiveEquiv T h h')
    (h₂ : FuturePredictiveEquiv T h' h'') :
    FuturePredictiveEquiv T h h'' := by
  exact HolonomyMemory.futurePredictiveEquiv_trans T h₁ h₂

/-- The identity continuation is included in the future comparison, so future
predictive equality implies current equality. -/
theorem futurePredictiveEquiv_implies_currentEventEquiv
    (T : RouteTransportContract)
    {i : T.Interface}
    {h h' : T.History i}
    (hEq : FuturePredictiveEquiv T h h') :
    CurrentEventEquiv T h h' := by
  exact HolonomyMemory.futurePredictiveEquiv_implies_currentEventEquiv T hEq

/-- Future-predictive equivalence is stable under every admitted push. -/
theorem futurePredictiveEquiv_push
    (T : RouteTransportContract)
    {i j : T.Interface}
    (γ : T.Continuation i j)
    {h h' : T.History i}
    (hEq : FuturePredictiveEquiv T h h') :
    FuturePredictiveEquiv T (T.push h γ) (T.push h' γ) := by
  exact HolonomyMemory.futurePredictiveEquiv_push T γ hEq

@[simp] theorem predictiveTransport_mk
    (T : RouteTransportContract)
    {i j : T.Interface}
    (γ : T.Continuation i j)
    (h : T.History i) :
    predictiveTransport T γ (Quotient.mk (PredictiveSetoid T i) h) =
      Quotient.mk (PredictiveSetoid T j) (T.push h γ) := by
  exact HolonomyMemory.predictiveTransport_mk T γ h

@[simp] theorem predictiveToCurrent_mk
    (T : RouteTransportContract)
    {i : T.Interface}
    (h : T.History i) :
    predictiveToCurrent T (Quotient.mk (PredictiveSetoid T i) h) =
      Quotient.mk (CurrentSetoid T i) h := by
  exact HolonomyMemory.predictiveToCurrent_mk T h

/-- The predictive-to-current comparison is reached: every current class has
at least one predictive class above it. -/
theorem predictiveToCurrent_surjective
    (T : RouteTransportContract)
    {i : T.Interface} :
    Function.Surjective (predictiveToCurrent T (i := i)) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro h
  exact ⟨Quotient.mk (PredictiveSetoid T i) h, rfl⟩

/-- Predictive transport by an identity continuation is extensionally the
identity action. -/
@[simp] theorem predictiveTransport_id
    (T : RouteTransportContract)
    {i : T.Interface} :
    predictiveTransport T (i := i) T.idCont = Transformation.identity := by
  funext m
  refine Quotient.inductionOn m ?_
  intro h
  simp only [predictiveTransport_mk, Transformation.identity_apply]
  exact congrArg (Quotient.mk (PredictiveSetoid T i)) (T.push_id h)

/-- Chronological raw composition is represented by functional action
composition: first `γ`, then `δ`, acts as `T_δ ∘ T_γ`. -/
theorem predictiveTransport_compose
    (T : RouteTransportContract)
    {i j k : T.Interface}
    (γ : T.Continuation i j)
    (δ : T.Continuation j k) :
    predictiveTransport T (T.compose γ δ) =
      Function.comp (predictiveTransport T δ) (predictiveTransport T γ) := by
  funext m
  refine Quotient.inductionOn m ?_
  intro h
  simp only [predictiveTransport_mk]
  exact congrArg (Quotient.mk (PredictiveSetoid T k))
    (T.push_compose h γ δ).symm

@[simp] theorem predictiveLoopAction_id
    (T : RouteTransportContract)
    {i : T.Interface} :
    predictiveLoopAction T (i := i) T.idCont = Transformation.identity := by
  exact predictiveTransport_id T

/-- Raw chronological loop composition maps to ordinary functional
composition in the semantic action image. -/
theorem predictiveLoopAction_compose
    (T : RouteTransportContract)
    {i : T.Interface}
    (first second : T.Continuation i i) :
    predictiveLoopAction T (T.compose first second) =
      Transformation.comp
        (predictiveLoopAction T second)
        (predictiveLoopAction T first) := by
  exact predictiveTransport_compose T first second

end MemoryMonoid
