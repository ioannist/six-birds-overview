import ClosureLadder
import SixBirds
import SixBirdsIII

/-!
Imported Foundations surface for the SAU Lean skeleton.

Sources:
- `formalization/inventory/imported_foundations.yml`
- `formalization/inventory/foundations_declarations.jsonl`
- `formalization/dependency_strategy/integration_strategy.json`

Foundations I, II, and III are local vendored Lake path dependencies. The
Foundations I copy is adapted in this repository to Lean v4.28.0 and imports as
`ClosureLadder`.
-/

#check ClosureOp
#check ClosureLadder
#check ClosureLadder.IdempotentEndo
#check ClosureLadder.MetaPackaging.pack

#check SixBirds.Role
#check SixBirds.FATCD
#check SixBirds.ChannelStatus
#check SixBirds.scoped_exact_six
#check SixBirds.typed_non_collapse

#check SixBirdsIII.BirdIntDomain
#check SixBirdsIII.Primitive
#check SixBirdsIII.PromotionStatus
#check SixBirdsIII.ClaimStatus
#check SixBirdsIII.GateStatus
#check SixBirdsIII.PromotionBridgeRecord
#check SixBirdsIII.ClaimRecord
#check SixBirdsIII.DefectRecord
