import QuotientAtlas.Core.Refinement

/-!
# QuotientAtlas.Core.AccessStatus

Four-way comparison of a declared quotient with the actual observational
access quotient, recovering and normalizing Foundations IV F10.
-/

namespace QuotientAtlas

/-- The candidate quotient loses no distinction visible to the access lens. -/
def NoVisibleLoss {X Q A : Type} (candidate : Lens X Q) (access : Lens X A) : Prop :=
  KernelRefines candidate access

/-- The candidate quotient carries no distinction invisible to the access lens. -/
def NoGhostDistinction {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) : Prop :=
  KernelRefines access candidate

/-- A pair merged by the candidate but split by access. -/
def VisibleLossPair {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) (x y : X) : Prop :=
  candidate x = candidate y ∧ access x ≠ access y

/-- A pair split by the candidate but merged by access. -/
def GhostDistinctionPair {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) (x y : X) : Prop :=
  access x = access y ∧ candidate x ≠ candidate y

inductive AccessStatus where
  | exactAccess
  | accessCoarsening
  | ghostRefinement
  | incomparableAccess
  deriving DecidableEq, Repr

/-- Compatibility name emphasizing that these are quotient-comparison statuses. -/
abbrev AccessComparisonStatus := @AccessStatus
/-- Semantics of the four status constructors. -/
def AccessStatusHolds {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) : AccessStatus → Prop
  | .exactAccess => NoVisibleLoss candidate access ∧ NoGhostDistinction candidate access
  | .accessCoarsening => ¬ NoVisibleLoss candidate access ∧ NoGhostDistinction candidate access
  | .ghostRefinement => NoVisibleLoss candidate access ∧ ¬ NoGhostDistinction candidate access
  | .incomparableAccess => ¬ NoVisibleLoss candidate access ∧ ¬ NoGhostDistinction candidate access

/-- Exactly one status applies. -/
def ExactlyOneAccessStatus {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) : Prop :=
  ∃ status : AccessStatus,
    AccessStatusHolds candidate access status ∧
      ∀ other : AccessStatus,
        AccessStatusHolds candidate access other → other = status

/-- Visible-loss absence is exactly one direction of kernel inclusion. -/
theorem noVisibleLoss_iff_coarsens {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) :
    NoVisibleLoss candidate access ↔ Coarsens candidate access := by
  exact (LessMore.coarsens_iff_kernelRefines candidate access).symm

/-- Ghost absence is exactly the reverse direction of kernel inclusion. -/
theorem noGhost_iff_reverseCoarsens {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) :
    NoGhostDistinction candidate access ↔ Coarsens access candidate := by
  exact (LessMore.coarsens_iff_kernelRefines access candidate).symm

/-- Exact access means equality of kernel relations. -/
theorem exactAccess_iff_sameKernel {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) :
    AccessStatusHolds candidate access .exactAccess ↔ SameKernel candidate access := by
  constructor
  · rintro ⟨h₁, h₂⟩ x y
    exact ⟨h₁ x y, h₂ x y⟩
  · intro h
    exact ⟨fun x y hxy => (h x y).1 hxy,
      fun x y hxy => (h x y).2 hxy⟩

/-- Every pair of lenses receives exactly one access status. -/
theorem access_status_partition {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) :
    ExactlyOneAccessStatus candidate access := by
  classical
  by_cases hloss : NoVisibleLoss candidate access
  · by_cases hghost : NoGhostDistinction candidate access
    · refine ⟨.exactAccess, ⟨hloss, hghost⟩, ?_⟩
      intro other hother
      cases other with
      | exactAccess => rfl
      | accessCoarsening => exact False.elim (hother.1 hloss)
      | ghostRefinement => exact False.elim (hother.2 hghost)
      | incomparableAccess => exact False.elim (hother.1 hloss)
    · refine ⟨.ghostRefinement, ⟨hloss, hghost⟩, ?_⟩
      intro other hother
      cases other with
      | exactAccess => exact False.elim (hghost hother.2)
      | accessCoarsening => exact False.elim (hother.1 hloss)
      | ghostRefinement => rfl
      | incomparableAccess => exact False.elim (hother.1 hloss)
  · by_cases hghost : NoGhostDistinction candidate access
    · refine ⟨.accessCoarsening, ⟨hloss, hghost⟩, ?_⟩
      intro other hother
      cases other with
      | exactAccess => exact False.elim (hloss hother.1)
      | accessCoarsening => rfl
      | ghostRefinement => exact False.elim (hother.2 hghost)
      | incomparableAccess => exact False.elim (hother.2 hghost)
    · refine ⟨.incomparableAccess, ⟨hloss, hghost⟩, ?_⟩
      intro other hother
      cases other with
      | exactAccess => exact False.elim (hloss hother.1)
      | accessCoarsening => exact False.elim (hghost hother.2)
      | ghostRefinement => exact False.elim (hloss hother.1)
      | incomparableAccess => rfl

/-- Public QAT-T1 name for the exhaustive and exclusive access-status partition. -/
theorem QAT_T1_access_status_partition {X Q A : Type}
    (candidate : Lens X Q) (access : Lens X A) :
    ExactlyOneAccessStatus candidate access :=
  access_status_partition candidate access

end QuotientAtlas
