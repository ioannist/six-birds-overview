import LessMore.Factorization
import LessMore.Predicates
import LessMore.Descent
import LessMore.Dynamics.StableEquiv

/-!
# QuotientAtlas.Adapters.LessMore

A deliberately thin adapter to Paper 1.  It exposes the reached-image
factorization vocabulary needed before the Atlas introduces its own quotient
and refinement theorems.  It also exposes Paper 1's fine-to-coarse relation names so every Phase-1 module uses one declaration of
each public name.
-/

namespace QuotientAtlas

abbrev FactorsThrough := @LessMore.FactorsThrough
abbrev FiberConstant := @LessMore.FiberConstant
abbrev Coarsens := @LessMore.Coarsens
abbrev KernelRefines := @LessMore.KernelRefines
end QuotientAtlas
