import B3.Semantics

/-! Package-dependent command and port types are retained inside a common tagged
external alphabet. No cross-package coercion is implicit. -/
namespace B3.Typed
variable {P R O : Type}

structure Family (P R O : Type) where
  State : P → Type
  Command : P → Type
  Port : P → Type
  Value : (p : P) → Port p → Type
  step : (p : P) → Command p → State p → Option (State p)
  read : (p : P) → (i : Port p) → State p → Value p i
  emit : (p : P) → (i : Port p) → Value p i → O
  ack : O
  source : R → P
  target : R → P
  transfer : (r : R) → State (source r) → Option (State (target r))
  rewriteOutput : R → O

abbrev State (F : Family P R O) := (p : P) × F.State p

inductive Event (F : Family P R O) where
  | command (p : P) (a : F.Command p)
  | observe (p : P) (i : F.Port p)
  | rewrite (r : R)

def dispatch [DecidableEq P] (F : Family P R O) : Machine (State F) (Event F) O
  | .command p a, ⟨q,x⟩ =>
    if h : q = p then
      match F.step p a (h ▸ x) with
      | none => .stop .semanticUndefined
      | some y => .ok ⟨p,y⟩ F.ack
    else .stop .outsideSignature
  | .observe p i, ⟨q,x⟩ =>
    if h : q = p then .ok ⟨q,x⟩ (F.emit p i (F.read p i (h ▸ x)))
    else .stop .outsideSignature
  | .rewrite r, ⟨q,x⟩ =>
    if h : q = F.source r then
      match F.transfer r (h ▸ x) with
      | none => .stop .semanticUndefined
      | some y => .ok ⟨F.target r,y⟩ (F.rewriteOutput r)
    else .stop .outsideSignature

theorem command_on [DecidableEq P] (F : Family P R O) (p : P)
    (a : F.Command p) (x : F.State p) :
    dispatch F (.command p a) ⟨p,x⟩ =
      match F.step p a x with
      | none => .stop .semanticUndefined
      | some y => .ok ⟨p,y⟩ F.ack := by simp [dispatch]

theorem command_wrong_package [DecidableEq P] (F : Family P R O)
    {q p : P} (h : q ≠ p) (a : F.Command p) (x : F.State q) :
    dispatch F (.command p a) ⟨q,x⟩ = .stop .outsideSignature := by simp [dispatch, h]

theorem rewrite_on [DecidableEq P] (F : Family P R O)
    (r : R) (x : F.State (F.source r)) :
    dispatch F (.rewrite r) ⟨F.source r,x⟩ =
      match F.transfer r x with
      | none => .stop .semanticUndefined
      | some y => .ok ⟨F.target r,y⟩ (F.rewriteOutput r) := by simp [dispatch]

/-- Retention is an additional comparison, not an automatic property of a rewrite.
The full Option equation includes domain reflection. -/
structure Retains (F : Family P R O) (r : R) where
  lift : F.State (F.source r) → F.State (F.target r)
  executes : ∀ x, F.transfer r x = some (lift x)
  command : F.Command (F.source r) → F.Command (F.target r)
  port : F.Port (F.source r) → F.Port (F.target r)
  operation : ∀ a x,
    (F.step (F.source r) a x).map lift = F.step (F.target r) (command a) (lift x)
  value : (i : F.Port (F.source r)) → F.Value (F.source r) i → F.Value (F.target r) (port i)
  observation : ∀ i x,
    value i (F.read (F.source r) i x) = F.read (F.target r) (port i) (lift x)
  emission : ∀ i v, F.emit (F.source r) i v = F.emit (F.target r) (port i) (value i v)

end B3.Typed
