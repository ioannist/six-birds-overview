import HolonomyMemory.Equivalences

namespace HolonomyMemory

def PredictiveSetoid
    (T : RouteTransportCore) (i : T.Interface) :
    Setoid (T.History i) where
  r := FuturePredictiveEquiv T
  iseqv := ⟨futurePredictiveEquiv_refl T, futurePredictiveEquiv_symm T, futurePredictiveEquiv_trans T⟩

def CurrentSetoid
    (T : RouteTransportCore) (i : T.Interface) :
    Setoid (T.History i) where
  r := CurrentEventEquiv T
  iseqv := ⟨currentEventEquiv_refl T, currentEventEquiv_symm T, currentEventEquiv_trans T⟩

abbrev PredictiveQuotient
    (T : RouteTransportCore) (i : T.Interface) :=
  Quotient (PredictiveSetoid T i)

abbrev CurrentQuotient
    (T : RouteTransportCore) (i : T.Interface) :=
  Quotient (CurrentSetoid T i)

theorem futurePredictiveEquiv_push
    (T : RouteTransportCore)
    {i j : T.Interface}
    (γ : T.Continuation i j)
    {h h' : T.History i}
    (hEq : FuturePredictiveEquiv T h h') :
    FuturePredictiveEquiv T (T.push h γ) (T.push h' γ) := by
  intro k δ e
  simpa [T.push_compose h γ δ, T.push_compose h' γ δ]
    using hEq (T.compose γ δ) e

def predictiveTransport
    (T : RouteTransportCore)
    {i j : T.Interface}
    (γ : T.Continuation i j) :
    PredictiveQuotient T i → PredictiveQuotient T j :=
  Quotient.lift
    (fun h => Quotient.mk (PredictiveSetoid T j) (T.push h γ))
    (fun _ _ hEq => Quotient.sound (futurePredictiveEquiv_push T γ hEq))

@[simp] theorem predictiveTransport_mk
    (T : RouteTransportCore)
    {i j : T.Interface}
    (γ : T.Continuation i j)
    (h : T.History i) :
    predictiveTransport T γ (Quotient.mk (PredictiveSetoid T i) h) =
      Quotient.mk (PredictiveSetoid T j) (T.push h γ) := by
  rfl

def predictiveToCurrent
    (T : RouteTransportCore)
    {i : T.Interface} :
    PredictiveQuotient T i → CurrentQuotient T i :=
  Quotient.lift
    (fun h => Quotient.mk (CurrentSetoid T i) h)
    (fun _ _ hEq =>
      Quotient.sound (futurePredictiveEquiv_implies_currentEventEquiv T hEq))

@[simp] theorem predictiveToCurrent_mk
    (T : RouteTransportCore)
    {i : T.Interface}
    (h : T.History i) :
    predictiveToCurrent T (Quotient.mk (PredictiveSetoid T i) h) =
      Quotient.mk (CurrentSetoid T i) h := by
  rfl

def currentTransport
    (T : RouteTransportCore)
    {i j : T.Interface}
    (γ : T.Continuation i j) :
    CurrentCompatible T γ →
    CurrentQuotient T i → CurrentQuotient T j :=
  fun hCompat =>
  Quotient.lift
    (fun h => Quotient.mk (CurrentSetoid T j) (T.push h γ))
    (fun _ _ hEq => Quotient.sound (currentEventEquiv_push T γ hCompat hEq))

@[simp] theorem currentTransport_mk
    (T : RouteTransportCore)
    {i j : T.Interface}
    (γ : T.Continuation i j)
    (hCompat : CurrentCompatible T γ)
    (h : T.History i) :
    currentTransport T γ hCompat (Quotient.mk (CurrentSetoid T i) h) =
      Quotient.mk (CurrentSetoid T j) (T.push h γ) := by
  rfl

theorem predictiveToCurrent_commutes_with_transport
    (T : RouteTransportCore)
    {i j : T.Interface}
    (γ : T.Continuation i j)
    (hCompat : CurrentCompatible T γ)
    (q : PredictiveQuotient T i) :
    currentTransport T γ hCompat (predictiveToCurrent T q) =
      predictiveToCurrent T (predictiveTransport T γ q) := by
  induction q using Quotient.ind
  simp

/-- Identity and composition hold on quotient transport even when the core
does not identify continuation expressions by categorical laws. -/
@[simp] theorem predictiveTransport_id
    (T : RouteTransportCore) {i : T.Interface} (q : PredictiveQuotient T i) :
    predictiveTransport T T.idCont q = q := by
  induction q using Quotient.ind with
  | _ h => simp [T.push_id]

theorem predictiveTransport_compose
    (T : RouteTransportCore) {i j k : T.Interface}
    (γ : T.Continuation i j) (δ : T.Continuation j k)
    (q : PredictiveQuotient T i) :
    predictiveTransport T (T.compose γ δ) q =
      predictiveTransport T δ (predictiveTransport T γ q) := by
  induction q using Quotient.ind with
  | _ h => simp [T.push_compose]

theorem currentCompatible_id (T : RouteTransportCore) (i : T.Interface) :
    CurrentCompatible T (T.idCont (i := i)) := by
  intro h h' hEq
  simpa [T.push_id] using hEq

theorem currentCompatible_compose
    (T : RouteTransportCore) {i j k : T.Interface}
    (γ : T.Continuation i j) (δ : T.Continuation j k)
    (hγ : CurrentCompatible T γ) (hδ : CurrentCompatible T δ) :
    CurrentCompatible T (T.compose γ δ) := by
  intro h h' hEq
  simpa [T.push_compose] using hδ (hγ hEq)

@[simp] theorem currentTransport_id
    (T : RouteTransportCore) {i : T.Interface} (q : CurrentQuotient T i) :
    currentTransport T T.idCont (currentCompatible_id T i) q = q := by
  induction q using Quotient.ind with
  | _ h => simp [T.push_id]

theorem currentTransport_compose
    (T : RouteTransportCore) {i j k : T.Interface}
    (γ : T.Continuation i j) (δ : T.Continuation j k)
    (hγ : CurrentCompatible T γ) (hδ : CurrentCompatible T δ)
    (q : CurrentQuotient T i) :
    currentTransport T (T.compose γ δ) (currentCompatible_compose T γ δ hγ hδ) q =
      currentTransport T δ hδ (currentTransport T γ hγ q) := by
  induction q using Quotient.ind with
  | _ h => simp [T.push_compose]

/-- Current compatibility is necessary as well as sufficient for descent of
the representative push, rather than merely a hypothesis of a chosen lift. -/
theorem currentCompatible_iff_transport_exists
    (T : RouteTransportCore) {i j : T.Interface} (γ : T.Continuation i j) :
    CurrentCompatible T γ ↔
      ∃ f : CurrentQuotient T i → CurrentQuotient T j,
        ∀ h : T.History i,
          f (Quotient.mk (CurrentSetoid T i) h) =
            Quotient.mk (CurrentSetoid T j) (T.push h γ) := by
  constructor
  · intro hCompat
    exact ⟨currentTransport T γ hCompat, fun _ => rfl⟩
  · rintro ⟨f, hf⟩ h h' hEq
    have hClasses : Quotient.mk (CurrentSetoid T j) (T.push h γ) =
        Quotient.mk (CurrentSetoid T j) (T.push h' γ) := by
      rw [← hf h, ← hf h']
      exact congrArg f (Quotient.sound hEq)
    exact Quotient.exact hClasses

theorem predictiveToCurrent_surjective
    (T : RouteTransportCore) (i : T.Interface) :
    ∀ q : CurrentQuotient T i,
      ∃ m : PredictiveQuotient T i, predictiveToCurrent T m = q := by
  intro q
  induction q using Quotient.ind with
  | _ h => exact ⟨Quotient.mk (PredictiveSetoid T i) h, rfl⟩

end HolonomyMemory
