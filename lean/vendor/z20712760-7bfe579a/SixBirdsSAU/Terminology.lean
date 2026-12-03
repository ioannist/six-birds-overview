import SixBirdsSAU.ImportedFoundations
import SixBirdsSAU.FoundationsICompat

/-!
SAU paper-facing terminology.

Primary source: `paper/notation_and_terminology.md`, especially the canonical
status-family ledger. These enums intentionally follow the paper ledger even
when a vendored Foundations enum has a wider or older constructor set.
-/

namespace SixBirdsSAU

abbrev F2Role := SixBirds.Role
abbrev F2FATCD := SixBirds.FATCD
abbrev F2ChannelStatus := SixBirds.ChannelStatus
abbrev F2ScopedExactSix := SixBirds.scoped_exact_six
theorem F2TypedNonCollapse {r s : SixBirds.Role} :
    r ≠ s → SixBirds.ForbiddenCollapse r s :=
  SixBirds.typed_non_collapse

abbrev F3BirdIntDomain := SixBirdsIII.BirdIntDomain
abbrev F3Primitive := SixBirdsIII.Primitive
abbrev F3PromotionStatus := SixBirdsIII.PromotionStatus
abbrev F3ClaimStatus := SixBirdsIII.ClaimStatus
abbrev F3GateStatus := SixBirdsIII.GateStatus
abbrev F3PromotionBridgeRecord := SixBirdsIII.PromotionBridgeRecord
abbrev F3ClaimRecord := SixBirdsIII.ClaimRecord
abbrev F3DefectRecord := SixBirdsIII.DefectRecord

inductive RoleChannelStatus where
  | activeProjection
  | belowThreshold
  | collapsedBoundaryCase
  | absentWithRecord
  | inapplicableOutsideScope
  deriving DecidableEq, Repr

inductive DirectedCellStatus where
  | outsideScope
  | absent
  | blocked
  | undefinedCircular
  | collapsed
  | belowThreshold
  | trivial
  | implicit
  | action
  deriving DecidableEq, Repr

inductive PairObservableStatus where
  | real
  | blocked
  | fallbackOnly
  | dirty
  | missingSource
  | outsideScope
  deriving DecidableEq, Repr

inductive PaperPromotionStatus where
  | strict
  | nonStrict
  | blocked
  | unstable
  | smuggled
  | outsideScope
  | failedGate
  deriving DecidableEq, Repr

inductive PaperClaimStatus where
  | accepted
  | visibleOnly
  | suppressed
  | overread
  | undefinedCircular
  | blocked
  | outsideScope
  deriving DecidableEq, Repr

inductive PaperGateStatus where
  | pass
  | fail
  | blocked
  | outsideScope
  | deferred
  deriving DecidableEq, Repr

inductive PaperSquareStatus where
  | exact
  | defective
  | noFiller
  | blocked
  | undefinedCircular
  | outsideScope
  deriving DecidableEq, Repr

def RoleChannelStatus.toF2 : RoleChannelStatus → SixBirds.ChannelStatus
  | .activeProjection => .activeProjection
  | .belowThreshold => .belowThreshold
  | .collapsedBoundaryCase => .collapsedBoundaryCase
  | .absentWithRecord => .absentWithRecord
  | .inapplicableOutsideScope => .inapplicableOutsideScope

def RoleChannelStatus.toF3 : RoleChannelStatus → SixBirdsIII.RoleStatus
  | .activeProjection => .activeProjection
  | .belowThreshold => .belowThreshold
  | .collapsedBoundaryCase => .collapsedBoundaryCase
  | .absentWithRecord => .absentWithRecord
  | .inapplicableOutsideScope => .inapplicableOutsideScope

def DirectedCellStatus.toF3 : DirectedCellStatus → SixBirdsIII.CellStatus
  | .outsideScope => .outsideScope
  | .absent => .absent
  | .blocked => .blocked
  | .undefinedCircular => .undefinedCircular
  | .collapsed => .collapsed
  | .belowThreshold => .belowThreshold
  | .trivial => .trivial
  | .implicit => .implicit
  | .action => .action

def PairObservableStatus.toF3? : PairObservableStatus → Option SixBirdsIII.PairStatus
  | .real => some .real
  | .blocked => some .blocked
  | .fallbackOnly => none
  | .dirty => none
  | .missingSource => none
  | .outsideScope => none

def PaperPromotionStatus.toF3? : PaperPromotionStatus → Option SixBirdsIII.PromotionStatus
  | .strict => some .strict
  | .nonStrict => some .nonStrict
  | .blocked => none
  | .unstable => some .failedStability
  | .smuggled => some .failedNoSmuggling
  | .outsideScope => some .outsideScope
  | .failedGate => none

def PaperClaimStatus.toF3? : PaperClaimStatus → Option SixBirdsIII.ClaimStatus
  | .accepted => some .accepted
  | .visibleOnly => none
  | .suppressed => none
  | .overread => none
  | .undefinedCircular => some .undefinedCircular
  | .blocked => some .blocked
  | .outsideScope => some .outsideScope

def PaperGateStatus.toF3? : PaperGateStatus → Option SixBirdsIII.GateStatus
  | .pass => some .pass
  | .fail => some .fail
  | .blocked => none
  | .outsideScope => some .outsideScope
  | .deferred => none

def PaperSquareStatus.toF3? : PaperSquareStatus → Option SixBirdsIII.SqStatus
  | .exact => some .exact
  | .defective => none
  | .noFiller => none
  | .blocked => some .blocked
  | .undefinedCircular => some .undefinedCircular
  | .outsideScope => some .outsideScope

end SixBirdsSAU
