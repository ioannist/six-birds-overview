import ResourceAccessibility.Language.Model

namespace ResourceAccessibility.Language.DirectTable

/-- A direct-address table stores one output for every encoded input. -/
structure Code (Input Output : Type) where
  value : Input → Output

/-- The address model is explicit package data.  A unit online lookup does not
claim machine-independent constant time. -/
structure AddressPolicy (Input Output : Type) where
  serializedSize : Code Input Output → Nat
  setupCost : Code Input Output → Nat
  storageCost : Code Input Output → Nat
  workspaceCost : Nat
  inputQueries : Nat

/-- Direct-address evaluation under one declared address policy. -/
def model {Input Output : Type} (policy : AddressPolicy Input Output) :
    ExecutableModel Input Output Unit where
  Code := Code Input Output
  Trace := Unit
  eval := fun _ code input => some (code.value input, ())
  codeSize := policy.serializedSize
  onlineTime := fun _ => 1
  workspace := fun _ => policy.workspaceCost
  inputQueries := fun _ => policy.inputQueries
  oracleQueries := fun _ => 0
  protocolRounds := fun _ => 1
  setupTime := policy.setupCost
  storage := policy.storageCost
  maintenance := fun _ => 0

/-- Every supplied direct table evaluates to its stored function. -/
theorem model_evaluates {Input Output : Type}
    (policy : AddressPolicy Input Output)
    (code : Code Input Output) (input : Input) :
    (model policy).eval () code input = some (code.value input, ()) := by
  rfl

end ResourceAccessibility.Language.DirectTable
