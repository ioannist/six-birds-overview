import MemoryMonoid.Classification

universe u v w

namespace MemoryMonoid

/-- The finite loopwise diagnostic panel used by the exact Phase-4 collision.
It contains interface cardinalities and the maximum moved-class score of the
listed loops, but no invariant of their generated closure. -/
structure LegacyLoopPanel where
  currentClasses : Nat
  predictiveClasses : Nat
  maximumCurrentFiber : Nat
  predictiveWitnessPairs : Nat
  generatorCount : Nat
  currentMovedNumerator : Nat
  currentMovedDenominator : Nat
  predictiveMovedNumerator : Nat
  predictiveMovedDenominator : Nat
  deriving DecidableEq, Repr

/-- A deliberately strong marginal summary of one listed generator. -/
structure GeneratorMarginal where
  movedCount : Nat
  rank : Nat
  height : Nat
  period : Nat
  idempotent : Bool
  deriving DecidableEq, Repr

/-- A diagnostic fails to determine an invariant when two inputs have the same
diagnostic value and different invariant values. -/
def FailsToDetermine
    {A : Type u}
    {D : Type v}
    {I : Type w}
    (diagnostic : A → D)
    (invariant : A → I) : Prop :=
  ∃ x y, diagnostic x = diagnostic y ∧ invariant x ≠ invariant y

/-- Any explicit collision proves failure of determination. -/
theorem failsToDetermine_of_collision
    {A : Type u}
    {D : Type v}
    {I : Type w}
    {diagnostic : A → D}
    {invariant : A → I}
    {x y : A}
    (hDiagnostic : diagnostic x = diagnostic y)
    (hInvariant : invariant x ≠ invariant y) :
    FailsToDetermine diagnostic invariant := by
  exact ⟨x, y, hDiagnostic, hInvariant⟩

/-- A finite panel of per-generator marginal summaries. -/
abbrev GeneratorMarginalPanel := List GeneratorMarginal

/-- An exact collision rules out every decoder from the diagnostic alone. -/
theorem no_decoder_of_collision
    {A : Type u}
    {D : Type v}
    {I : Type w}
    {diagnostic : A → D}
    {invariant : A → I}
    {x y : A}
    (hDiagnostic : diagnostic x = diagnostic y)
    (hInvariant : invariant x ≠ invariant y) :
    ¬ ∃ decode : D → I, ∀ a, decode (diagnostic a) = invariant a := by
  intro hDecoder
  rcases hDecoder with ⟨decode, hDecode⟩
  apply hInvariant
  calc
    invariant x = decode (diagnostic x) := (hDecode x).symm
    _ = decode (diagnostic y) := by rw [hDiagnostic]
    _ = invariant y := hDecode y

end MemoryMonoid
