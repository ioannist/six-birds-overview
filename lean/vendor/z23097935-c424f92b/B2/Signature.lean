import Std

/-! B2's finite interface. This is indexed data, not a byte serializer.
The source-indexed finite carrier pattern is adapted from B1 `TypedWhy.Basic`.
See references/PHASE_01_CITATIONS.md. -/
namespace B2

structure FiniteCarrier (X : Type) where
  size : Nat
  decode : Fin size → X
  encode : X → Fin size
  decode_encode : ∀ x, decode (encode x) = x
  encode_decode : ∀ i, encode (decode i) = i

def finCarrier (n : Nat) : FiniteCarrier (Fin n) :=
  ⟨n, id, id, fun _ => rfl, fun _ => rfl⟩

def FiniteCarrier.elements {X : Type} (E : FiniteCarrier X) : List X :=
  (List.finRange E.size).map E.decode

theorem FiniteCarrier.complete {X : Type} (E : FiniteCarrier X) (x : X) :
    x ∈ E.elements := by
  exact List.mem_map.mpr ⟨E.encode x, by simp, E.decode_encode x⟩

structure Signature where
  commands : Nat
  observations : Nat
  width : Fin observations → Nat

abbrev Signature.Command (σ : Signature) := Fin σ.commands
abbrev Signature.Observation (σ : Signature) := Fin σ.observations
abbrev Signature.Value (σ : Signature) (i : σ.Observation) := Fin (σ.width i)

/-- Finite search returns an actual witness or an exhaustive negative proof.
Adapted from B1 `TypedWhy.FiniteSearch.searchList`, without a Horn dependency. -/
inductive Search {X : Type} (p : X → Prop) (xs : List X) : Type where
  | found (value : X) (member : value ∈ xs) (holds : p value)
  | absent (no : ∀ x, x ∈ xs → ¬ p x)

def search {X : Type} (p : X → Prop) [DecidablePred p] :
    (xs : List X) → Search p xs
  | [] => .absent (by intro x hx; cases hx)
  | x :: xs =>
    if h : p x then .found x (by simp) h else
      match search p xs with
      | .found y hy hp => .found y (by simp [hy]) hp
      | .absent hn => .absent (by
          intro y hy hp
          rcases List.mem_cons.mp hy with he | ht
          · subst y; exact h hp
          · exact hn y ht hp)

end B2
