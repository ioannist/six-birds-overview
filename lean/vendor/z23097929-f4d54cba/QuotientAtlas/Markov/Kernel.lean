import QuotientAtlas.Basic

/-!
# QuotientAtlas.Markov.Kernel

A Mathlib-free common-denominator presentation of a finite rational kernel.
The exact executable audit uses the same representation.  The abstract
lumpability theorems below use block-mass profiles so that their proof does not
depend on a particular finite-sum library.
-/

namespace QuotientAtlas.Markov

/-- Sum a natural-valued function over `Fin n`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
        finSumNat n (fun i => f i.succ)

/-- Exact finite rational kernel using nonnegative integer numerators and one
positive common denominator. -/
structure RationalKernel (n : Nat) where
  denominator : Nat
  denominator_pos : 0 < denominator
  numerator : Fin n → Fin n → Nat
  row_sum : ∀ i, finSumNat n (numerator i) = denominator

namespace RationalKernel

/-- Pointwise equality is equality of the represented rational transition
probabilities when the denominator is shared. -/
def SameRow {n : Nat} (P : RationalKernel n) (i j : Fin n) : Prop :=
  ∀ u, P.numerator i u = P.numerator j u

/-- A deterministic map as a denominator-one rational kernel.  The row-sum
certificate is kept as a construction target in the uncompiled source and is
instantiated explicitly in the finite model files. -/
def DiracNumerator {n : Nat} (F : Fin n → Fin n) (i j : Fin n) : Nat :=
  if F i = j then 1 else 0

end RationalKernel

end QuotientAtlas.Markov
