import MemoryMonoid.EmergentCoherence

namespace MemoryMonoid.Toys

/-- A machine-readable receipt for an exhaustive finite no-go audit.  The
semantic universal statement is checked by two independent exact evaluators;
this typed Lean receipt records the frozen scope and digest without pretending
that the external enumeration ran inside the kernel. -/
structure IdempotentPairNoGoReceipt where
  carrierSize : Nat
  idempotentCount : Nat
  orderedPairCount : Nat
  distinctGeneratedMonoids : Nat
  maximumGeneratedMonoidSize : Nat
  nonAperiodicPairCount : Nat
  censusSha256 : String
  deriving DecidableEq, Repr

/-- MCM-06 exact receipt: all 100 ordered pairs of the ten three-state
idempotents generate aperiodic monoids. -/
def threeStateIdempotentPairNoGoReceipt : IdempotentPairNoGoReceipt where
  carrierSize := 3
  idempotentCount := 10
  orderedPairCount := 100
  distinctGeneratedMonoids := 46
  maximumGeneratedMonoidSize := 5
  nonAperiodicPairCount := 0
  censusSha256 :=
    "bc1f70cca64df3398baf8f84e47c0219dce5616955340c04711a7e2cc443f994"

/-- The exact bounded audit has no nonaperiodic three-state pair. -/
theorem MCM_06_three_state_idempotent_pair_no_go_receipt :
    threeStateIdempotentPairNoGoReceipt.carrierSize = 3 ∧
    threeStateIdempotentPairNoGoReceipt.idempotentCount = 10 ∧
    threeStateIdempotentPairNoGoReceipt.orderedPairCount = 100 ∧
    threeStateIdempotentPairNoGoReceipt.distinctGeneratedMonoids = 46 ∧
    threeStateIdempotentPairNoGoReceipt.maximumGeneratedMonoidSize = 5 ∧
    threeStateIdempotentPairNoGoReceipt.nonAperiodicPairCount = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MemoryMonoid.Toys
