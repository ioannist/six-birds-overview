import QuotientAtlas.Core.Refinement
import QuotientAtlas.Core.CommonRefinement
import QuotientAtlas.Deterministic.StableClosure
import QuotientAtlas.Deterministic.FiniteTermination
import QuotientAtlas.Markov.Lumpability
import QuotientAtlas.Markov.LagLumpability
import QuotientAtlas.Markov.SupportRelative
import QuotientAtlas.Tolerance.KernelBoundary

namespace InterfacePrice
namespace Adapters
namespace QuotientAtlas

/-- Phase-0 import receipt. No theorem equivalence is asserted here. -/
def sourceSurface : List String :=
  [
    "QuotientAtlas.Core.Refinement",
    "QuotientAtlas.Core.CommonRefinement",
    "QuotientAtlas.Deterministic.StableClosure",
    "QuotientAtlas.Deterministic.FiniteTermination",
    "QuotientAtlas.Markov.Lumpability",
    "QuotientAtlas.Markov.LagLumpability",
    "QuotientAtlas.Markov.SupportRelative",
    "QuotientAtlas.Tolerance.KernelBoundary"
  ]

theorem sourceSurface_complete : sourceSurface.length = 8 := by decide

end QuotientAtlas
end Adapters
end InterfacePrice
