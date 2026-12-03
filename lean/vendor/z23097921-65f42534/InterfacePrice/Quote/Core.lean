import InterfacePrice.Goals
import InterfacePrice.Moves
import InterfacePrice.CostProfile
import InterfacePrice.Registry.Status

/-!
# InterfacePrice.Quote.Core

Goal-indexed candidate families and their feasible members.
-/

universe u

namespace InterfacePrice

/-- A typed interface/package move together with its target package and
structural burden profile.  Goal and admissibility proofs live in the family
because the same move may be feasible for one goal and infeasible for another. -/
structure InterfaceCandidate (Package : Type u) where
  candidateId : String
  moveKind : MoveKind
  targetPackage : Package
  cost : InterfaceCostProfile
  sourceReceiptId : String

/-- A finite candidate family is indexed by one frozen goal contract and by
semantic predicates for admissibility and goal satisfaction. -/
structure CandidateFamilyContract (Package : Type u) where
  familyId : String
  goalContract : GoalContract
  goalPredicate : Package → Prop
  admissible : InterfaceCandidate Package → Prop
  candidates : List (InterfaceCandidate Package)
  costEquivalenceId : String
  completenessStatus : Registry.CandidateCompletenessStatus

namespace CandidateFamilyContract

/-- A candidate is feasible exactly when it is declared, admissible, and
satisfies the family goal. -/
def Feasible
    (family : CandidateFamilyContract Package)
    (candidate : InterfaceCandidate Package) : Prop :=
  candidate ∈ family.candidates ∧
  family.admissible candidate ∧
  family.goalPredicate candidate.targetPackage

/-- Phase-1 quotes are always indexed by both the goal and the family. -/
def quoteIndex
    (family : CandidateFamilyContract Package) : String × String :=
  (family.goalContract.goalId, family.familyId)

end CandidateFamilyContract

end InterfacePrice
