import SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair
import SixBirdsMetaMath.FoundationsIV.Access.NoFreeDistinction

namespace InterfacePrice
namespace Adapters
namespace FoundationsIV

/-- Phase-0 import receipt. No theorem equivalence is asserted here. -/
def sourceSurface : List String :=
  [
    "SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair",
    "SixBirdsMetaMath.FoundationsIV.Access.NoFreeDistinction"
  ]

theorem sourceSurface_complete : sourceSurface.length = 2 := by decide

end FoundationsIV
end Adapters
end InterfacePrice
