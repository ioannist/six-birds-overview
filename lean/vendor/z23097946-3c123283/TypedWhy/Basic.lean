import Std

/-! Phase-0 definitions, not completed TW-T0--TW-T8 research theorems. -/
namespace TypedWhy
universe u

/-- Explicit finite enumeration with inverse: no default element and no choice. -/
structure FiniteCarrier (A : Type u) where
  size : Nat
  decode : Fin size → A
  encode : A → Fin size
  decode_encode : ∀ a, decode (encode a) = a
  encode_decode : ∀ i, encode (decode i) = i

def finCarrier (n : Nat) : FiniteCarrier (Fin n) where
  size := n
  decode := id
  encode := id
  decode_encode := fun _ => rfl
  encode_decode := fun _ => rfl

structure SourceRef where
  sourceId : Nat
  version : Nat
  deriving DecidableEq, Repr

/-- Identifiers bind serialized attachments; they are not semantic proofs. -/
structure ContextKey where
  packageId : Nat
  languageId : Nat
  modelScopeId : Nat
  targetId : Nat
  regimeId : Nat
  evaluatorId : Nat
  sourcePolicyId : Nat
  deriving DecidableEq, Repr

theorem sourceVersion_preserved {s t : SourceRef} (h : s = t) :
    s.version = t.version := congrArg SourceRef.version h

/-- A complete covered list is separate from the predicate it covers. -/
structure Coverage {A : Type u} (P : A → Prop) (xs : List A) : Prop where
  sound : ∀ a, a ∈ xs → P a
  covers : ∀ a, P a → a ∈ xs

end TypedWhy
