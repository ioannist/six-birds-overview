import Mathlib

namespace ResourceAccessibility

inductive ProofGrade where
  | contractFrozen
  | projectProved
  | sourceImported
  | exactFinite
  | externalApplication
  | writtenUncompiled
  | kernelVerified
  deriving Repr, DecidableEq, BEq

inductive CompletenessStatus where
  | notClaimed
  | certifiedSoundOnly
  | certifiedComplete
  | certifiedIncomplete
  deriving Repr, DecidableEq, BEq

inductive AccessFailureKind where
  | accessible
  | noSemanticFactor
  | noCodeInLanguage
  | overBudget
  | notVerified
  | missingCompleteness
  | missingRealizationSupport
  | undefinedOnScope
  | unknownAtGrade
  deriving Repr, DecidableEq, BEq

inductive QueryStructure where
  | zeroQuery
  | oneQuery
  | boundedNonadaptive (bound : Nat)
  | boundedAdaptive (bound : Nat)
  deriving Repr, DecidableEq, BEq

structure ResourceProfile where
  descriptionSize : Nat
  onlineTime : Nat
  workspace : Nat
  inputQueries : Nat
  oracleQueries : Nat
  setupTime : Nat
  storage : Nat
  verificationTime : Nat
  maintenance : Nat
  protocolRounds : Nat
  deriving Repr, DecidableEq, BEq

namespace ResourceProfile

def le (a b : ResourceProfile) : Prop :=
  a.descriptionSize ≤ b.descriptionSize ∧
  a.onlineTime ≤ b.onlineTime ∧
  a.workspace ≤ b.workspace ∧
  a.inputQueries ≤ b.inputQueries ∧
  a.oracleQueries ≤ b.oracleQueries ∧
  a.setupTime ≤ b.setupTime ∧
  a.storage ≤ b.storage ∧
  a.verificationTime ≤ b.verificationTime ∧
  a.maintenance ≤ b.maintenance ∧
  a.protocolRounds ≤ b.protocolRounds

instance : LE ResourceProfile := ⟨le⟩

/-- Componentwise resource comparison is decidable because every coordinate is
an explicitly stored natural number. -/
instance (a b : ResourceProfile) : Decidable (a ≤ b) := by
  change Decidable (ResourceProfile.le a b)
  unfold ResourceProfile.le
  infer_instance

theorem le_refl (a : ResourceProfile) : a ≤ a := by
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : ResourceProfile} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases hab with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  rcases hbc with ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩
  exact ⟨Nat.le_trans h1 k1, Nat.le_trans h2 k2, Nat.le_trans h3 k3,
    Nat.le_trans h4 k4, Nat.le_trans h5 k5, Nat.le_trans h6 k6,
    Nat.le_trans h7 k7, Nat.le_trans h8 k8, Nat.le_trans h9 k9,
    Nat.le_trans h10 k10⟩

def add (a b : ResourceProfile) : ResourceProfile where
  descriptionSize := a.descriptionSize + b.descriptionSize
  onlineTime := a.onlineTime + b.onlineTime
  workspace := a.workspace + b.workspace
  inputQueries := a.inputQueries + b.inputQueries
  oracleQueries := a.oracleQueries + b.oracleQueries
  setupTime := a.setupTime + b.setupTime
  storage := a.storage + b.storage
  verificationTime := a.verificationTime + b.verificationTime
  maintenance := a.maintenance + b.maintenance
  protocolRounds := a.protocolRounds + b.protocolRounds

end ResourceProfile

inductive ExtendedCost where
  | finite (profile : ResourceProfile)
  | infinity (reason : AccessFailureKind)
  deriving Repr, DecidableEq, BEq

structure AccessibilityOutcome where
  semantic : AccessFailureKind
  language : AccessFailureKind
  budget : AccessFailureKind
  verification : AccessFailureKind
  completeness : AccessFailureKind
  realization : AccessFailureKind
  deriving Repr, DecidableEq, BEq

end ResourceAccessibility
