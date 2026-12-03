import TypedWhy.Basic
namespace TypedWhy
universe u

structure ModelScope (M : Type u) where
  carrier : FiniteCarrier M
  admitted : M → Bool

def ModelScope.Inhabited {M : Type u} (S : ModelScope M) : Prop :=
  ∃ m, S.admitted m = true

def Forced {M : Type u} (S : ModelScope M) (truth : M → Bool) : Prop :=
  ∀ m, S.admitted m = true → truth m = true

def Impossible {M : Type u} (S : ModelScope M) (truth : M → Bool) : Prop :=
  ∀ m, S.admitted m = true → truth m = false

def Contingent {M : Type u} (S : ModelScope M) (truth : M → Bool) : Prop :=
  ∃ m n, S.admitted m = true ∧ S.admitted n = true ∧
    truth m = true ∧ truth n = false

/-- Witness-bearing codomain of the future classifier; no classifier assumed. -/
inductive ModalEvidence {M : Type u} (S : ModelScope M) (truth : M → Bool) : Type u where
  | noAdmittedModels (empty : ∀ m, S.admitted m = false)
  | forced (nonempty : S.Inhabited) (proof : Forced S truth)
  | impossible (nonempty : S.Inhabited) (proof : Impossible S truth)
  | contingent (yes no : M) (yesAdmitted : S.admitted yes = true)
      (noAdmitted : S.admitted no = true) (yesTruth : truth yes = true)
      (noTruth : truth no = false)

/-- Parsing, scope filtering and partial evaluation are different rejections. -/
inductive QueryIssue where
  | malformed (detail : String)
  | illTyped (detail : String)
  | outsideScope (detail : String)
  | incompleteModelCatalog (missingModelIndex : Nat)
  | undefinedAtAdmittedModel (modelIndex : Nat)
  deriving DecidableEq, Repr

theorem forced_of_no_admitted {M : Type u} (S : ModelScope M)
    (truth : M → Bool) (h : ∀ m, S.admitted m ≠ true) : Forced S truth := by
  intro m hm
  exact False.elim (h m hm)

theorem impossible_of_no_admitted {M : Type u} (S : ModelScope M)
    (truth : M → Bool) (h : ∀ m, S.admitted m ≠ true) : Impossible S truth := by
  intro m hm
  exact False.elim (h m hm)

end TypedWhy
