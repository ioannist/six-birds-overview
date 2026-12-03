import InterfacePrice.Basic

namespace InterfacePrice
namespace Registry

inductive ContractStatus where
  | frozen
  | contractFrozen
  | frozenSecondary
  | imported
  | paperLevel
  | landed
  | superseded
  deriving Repr, DecidableEq

inductive CandidateCompletenessStatus where
  | notClaimedComplete
  | certifiedComplete (certificateId : String)
  | certifiedIncomplete (witnessId : String)
  deriving Repr, DecidableEq

inductive RegistryKind where
  | theorem
  | definition
  | goal
  | move
  | calibration
  | control
  | boundary
  deriving Repr, DecidableEq

end Registry
end InterfacePrice
