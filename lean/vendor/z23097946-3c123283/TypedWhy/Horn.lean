import TypedWhy.Language
namespace TypedWhy

abbrev Valuation (n : Nat) := Fin n → Bool

structure HornRule (n : Nat) where
  tokenId : Nat
  premises : List (Fin n)
  conclusion : Fin n
  source : SourceRef
  deriving DecidableEq

structure Denial (n : Nat) where
  tokenId : Nat
  premises : List (Fin n)
  source : SourceRef
  deriving DecidableEq

structure HornPackage (n : Nat) where
  seeds : List (Fin n)
  rules : List (HornRule n)
  denials : List (Denial n)

/-- Ordinary valuation semantics; it does not mention proof closure. -/
def HornPackage.Models {n : Nat} (P : HornPackage n) (w : Valuation n) : Prop :=
  (∀ a, a ∈ P.seeds → w a = true) ∧
  (∀ r, r ∈ P.rules → (∀ a, a ∈ r.premises → w a = true) →
    w r.conclusion = true) ∧
  (∀ d, d ∈ P.denials → ¬ (∀ a, a ∈ d.premises → w a = true))

/-- Ordered positive derivations; denials are not explosion rules. -/
inductive HornProof {n : Nat} (P : HornPackage n) : Fin n → Type where
  | seed (a : Fin n) (admitted : a ∈ P.seeds) : HornProof P a
  | step (r : HornRule n) (admitted : r ∈ P.rules)
      (children : ∀ a, a ∈ r.premises → HornProof P a) : HornProof P r.conclusion

/-- Membership in the positive closure, independently of modelhood. -/
def HornPackage.Derivable {n : Nat} (P : HornPackage n) (a : Fin n) : Prop :=
  Nonempty (HornProof P a)

def HornPackage.Closed {n : Nat} (P : HornPackage n) (K : Fin n → Prop) : Prop :=
  (∀ a, a ∈ P.seeds → K a) ∧
  ∀ r, r ∈ P.rules → (∀ a, a ∈ r.premises → K a) → K r.conclusion

def HornPackage.DenialSafe {n : Nat} (P : HornPackage n) (K : Fin n → Prop) : Prop :=
  ∀ d, d ∈ P.denials → ¬ (∀ a, a ∈ d.premises → K a)

/-- A candidate saturation output must carry both lower and upper certificates. -/
structure HornSaturationCertificate {n : Nat} (P : HornPackage n) where
  contains : Fin n → Bool
  derives : ∀ a, contains a = true → HornProof P a
  closed : P.Closed (fun a => contains a = true)

end TypedWhy
