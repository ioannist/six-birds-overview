import SixBirdsHiddenness.Terminology

/-!
Hiddenness paper §1 — module HistorySpace.

Typed carriers for substrates and bounded autonomous-lift histories.
-/

namespace SixBirdsHiddenness.Hiddenness.HistorySpace

/-- A computational substrate: a typed bounded instance family together
with the declared solver-prefix trace family used to generate histories. -/
structure substrate where
  Instance : Type u
  instanceSize : Instance → Nat
  instanceSizeBound : Nat
  solverPrefixTrace : Instance → Type v

/-- For a substrate `σ` and autonomous-lift internal-state family `L`,
`historySpace σ L` is a finite typed carrier of bounded histories with a
supplied `polynomialTimeHistory` predicate, not a TM runtime certificate.
Each history records its substrate input, lift trace, internal state,
predictive continuations, and FATCD audit bookkeeping. -/
structure historySpace (σ : substrate.{u, v})
    (L : (input : σ.Instance) → σ.solverPrefixTrace input → Type w) where
  History : Type x
  histories : List History
  histories_complete : ∀ h : History, h ∈ histories
  input : History → σ.Instance
  input_bounded : ∀ h : History, σ.instanceSize (input h) ≤ σ.instanceSizeBound
  solverPrefixTraceUnderLift : (h : History) → σ.solverPrefixTrace (input h)
  autonomousLiftInternalState :
    (h : History) → L (input h) (solverPrefixTraceUnderLift h)
  predictiveContinuations : History → Type y
  auditBookkeeping : History → F2FATCD
  polynomialTimeHistory : History → Prop
  polynomialTime_complete : ∀ h : History, polynomialTimeHistory h

end SixBirdsHiddenness.Hiddenness.HistorySpace
