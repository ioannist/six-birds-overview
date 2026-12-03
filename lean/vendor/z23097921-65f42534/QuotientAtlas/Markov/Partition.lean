import QuotientAtlas.Markov.Kernel
import QuotientAtlas.Finite.Partition

/-!
# QuotientAtlas.Markov.Partition

Surjective finite partitions and exact block-transition profiles.
-/

namespace QuotientAtlas.Markov

/-- A reached finite partition.  Surjectivity excludes ghost macro labels and
therefore gives uniqueness of quotient rows on every macro state. -/
structure MarkovPartition (n k : Nat) where
  label : Fin n → Fin k
  onto : Function.Surjective label

namespace MarkovPartition

/-- Forget only the reachability certificate. -/
def toFinitePartition {n k : Nat} (p : MarkovPartition n k) :
    QuotientAtlas.FinitePartition n k where
  label := p.label

/-- Same-block relation. -/
def SameBlock {n k : Nat} (p : MarkovPartition n k) (i j : Fin n) : Prop :=
  p.label i = p.label j

end MarkovPartition

/-- A proof-carrying block-mass view of one rational kernel through one reached
partition.  `Normalized` abstracts the row-sum statement; for the concrete
common-denominator model it means that each macro row sums to the denominator.
-/
structure BlockKernelData (State Block Weight : Type)
    [DecidableEq Block] where
  block : State → Block
  blockSurjective : Function.Surjective block
  mass : State → Block → Weight
  Normalized : (Block → Weight) → Prop
  normalized : ∀ i, Normalized (mass i)

end QuotientAtlas.Markov
