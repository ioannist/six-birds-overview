import B3.Availability

/-! Shared typed event/output data, without vector or buffer semantics. -/
namespace B3.Growing
open Access

inductive Event where
  | install (stage : Nat) (key : Key)
  | read (stage index : Nat)
  | flip (stage index : Nat)
  deriving DecidableEq, Repr

inductive Output where
  | ack | bit (value : Bool) | installed (index : Nat)
  deriving DecidableEq, Repr

def Event.stage : Event → Nat
  | .install n _ | .read n _ | .flip n _ => n

end B3.Growing
