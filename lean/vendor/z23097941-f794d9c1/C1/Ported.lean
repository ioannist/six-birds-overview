import C1.Probability

namespace C1
open scoped BigOperators

inductive Fault where
  | wrongPhase | invalidInput | uninitialized | inactive | executionDenied
  | unknownSource | sourceDenied | providerAbsent | unreleased | consumed
  | missingTicket | invalidTicket | badState | semanticUndefined
  deriving DecidableEq, Repr, Fintype

abbrev Outcome (X O : Type) := Fault ⊕ (X × O)

/-- Parent closure and a controlled invariant are separately typed. This
supplied closure does not assume any controlled transition is idempotent. -/
structure ParentClosure where
  Carrier : Type
  close : (Carrier → Prop) → (Carrier → Prop)
  extensive : ∀ p x, p x → close p x
  monotone : ∀ p q, (∀ x, p x → q x) → ∀ x, close p x → close q x
  idempotent : ∀ p x, close (close p) x ↔ close p x

/-- Concrete consequence closure of a declared family of valuations. -/
def semanticClosure (L M : Type) (sat : M → L → Prop) : ParentClosure where
  Carrier := L
  close := fun p a => ∀ m, (∀ b, p b → sat m b) → sat m a
  extensive := by intro p a ha m hm; exact hm a ha
  monotone := by intro p q hpq a ha m hm; exact ha m (fun b hb => hm b (hpq b hb))
  idempotent := by
    intro p a
    constructor
    · intro h m hm
      apply h m
      intro b hb
      exact hb m hm
    · intro h m hm
      apply h m
      intro b hb
      exact hm b (fun v hv => hv b hb)

/-- Finite initialized operational node. Local correctness is NOT a field. -/
structure Ported (X I O Q : Type) [Fintype X] [Fintype I] [Fintype O] where
  initial : X
  «public» : X → Q
  kernel : LadderCompose.StochasticKernel (X × I) (Outcome X O)
  parent : ParentClosure
  owner : Nat
  sourceVersion : Nat

/-- Assumptions and consequences are declared independently of normalization. -/
def SupportContract {X I O Q : Type} [Fintype X] [Fintype I] [Fintype O]
    (N : Ported X I O Q) (A : X → I → Prop)
    (G : X → I → Outcome X O → Prop) : Prop :=
  ∀ x i, A x i → ∀ y, 0 < N.kernel (x,i) y → G x i y

def probability {X I O Q : Type} [Fintype X] [Fintype I] [Fintype O]
    (N : Ported X I O Q) (x : X) (i : I)
    (p : Outcome X O → Prop) [DecidablePred p] : Rat :=
  ∑ y, if p y then N.kernel (x,i) y else 0

 theorem initialized_nonempty {X I O Q : Type} [Fintype X] [Fintype I] [Fintype O]
    (N : Ported X I O Q) : Nonempty X := ⟨N.initial⟩

/-- Discarding failure outcomes produces a subprobability, not a renormalized law. -/
 theorem success_plus_failure {X I O Q : Type} [Fintype X] [Fintype I] [Fintype O]
    (N : Ported X I O Q) (x : X) (i : I) :
    (∑ y : X × O, N.kernel (x,i) (.inr y)) +
    (∑ f : Fault, N.kernel (x,i) (.inl f)) = 1 := by
  have h := N.kernel.row_mass_one (x,i)
  simpa [LadderCompose.rowMass,Fintype.sum_sum_type,add_comm] using h

end C1
