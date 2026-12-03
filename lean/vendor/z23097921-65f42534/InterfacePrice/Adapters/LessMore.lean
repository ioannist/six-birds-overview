import LessMore.Factorization
import LessMore.Predicates
import LessMore.Repair
import LessMore.Dynamics.StableEquiv
import LessMore.Dynamics.Autonomy
import LessMore.NoScalarExchange

namespace InterfacePrice
namespace Adapters
namespace LessMore

/-- Phase-0 import receipt. No theorem equivalence is asserted here. -/
def sourceSurface : List String :=
  [
    "LessMore.Factorization",
    "LessMore.Predicates",
    "LessMore.Repair",
    "LessMore.Dynamics.StableEquiv",
    "LessMore.Dynamics.Autonomy",
    "LessMore.NoScalarExchange"
  ]

theorem sourceSurface_complete : sourceSurface.length = 6 := by decide

end LessMore
end Adapters
end InterfacePrice
