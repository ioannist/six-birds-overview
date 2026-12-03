import LessMore.Receipts

/-!
# Paper 1 local receipts

The Paper 1 four-coordinate receipt is inherited without semantic alteration.
The historical enrichment is defined separately in `HistoricalReceipt`.
-/
namespace BeforeBirds

abbrev LocalReceipt (Lost Added Freed Residual : Type) :=
  LessMore.TransitionReceipt Lost Added Freed Residual

end BeforeBirds
