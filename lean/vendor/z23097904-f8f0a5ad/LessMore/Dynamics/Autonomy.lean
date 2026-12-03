import LessMore.Dynamics.StableEquiv
import LessMore.Predicates

/-!
# LessMore.Dynamics.Autonomy

A typed certificate for LDML-T8: a finer interface fails to carry an endomap,
while a strict coarsening carries a nonconstant exact quotient law and loses an
explicit Boolean predicate.
-/

namespace LessMore.Dynamics

open LessMore

/-- The descended target behavior is nonconstant on the carrier. -/
def MacroNonconstant {X Q : Type} (F : X → X) (q : X → Q) : Prop :=
  ∃ x y : X, q (F x) ≠ q (F y)

/-- Complete finite certificate of autonomy by forgetting. -/
structure AutonomyByForgetting {X QFine QCoarse : Type}
    (F : X → X) (fine : X → QFine) (coarse : X → QCoarse) : Prop where
  coarsens : Coarsens fine coarse
  fineNotLawful : ¬ LawDescends fine F fine
  coarseLawful : LawDescends coarse F coarse
  macroNonconstant : MacroNonconstant F coarse
  lostPredicate : ∃ p : X → Bool,
    BoolDefinableBy fine p ∧ ¬ BoolDefinableBy coarse p

/-- A genuine merge plus the two lawhood verdicts produces an autonomy
certificate.  The lost predicate is supplied by LDML-T2. -/
theorem autonomy_of_genuine_merge {X QFine QCoarse : Type}
    (F : X → X) (fine : X → QFine) (coarse : X → QCoarse)
    (hcoarsens : Coarsens fine coarse)
    (hfine : ¬ LawDescends fine F fine)
    (hcoarse : LawDescends coarse F coarse)
    (hnonconstant : MacroNonconstant F coarse)
    (x y : X) (hmerge : coarse x = coarse y) (hsplit : fine x ≠ fine y) :
    AutonomyByForgetting F fine coarse := by
  refine ⟨hcoarsens, hfine, hcoarse, hnonconstant, ?_⟩
  exact genuine_merge_has_lost_predicate fine coarse x y hmerge hsplit

end LessMore.Dynamics
