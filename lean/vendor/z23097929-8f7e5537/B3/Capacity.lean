import B3.PredictiveBridge
import B3.Capacity.FiniteCounting

/-! B3-T4 complete finite machine images. The six lanes count control (including
clock/Used), working cells, varying program bytes, decoder parameters, advice,
and readable external stores. Fixed history-independent semantics are shared.
An image is a tuple of actual finite bit strings, not a metadata cost label. -/
namespace B3.Capacity
open Counting Residual

abbrev Image := List Bool × List Bool × List Bool × List Bool × List Bool × List Bool
abbrev Widths := Nat × Nat × Nat × Nat × Nat × Nat

instance : DecidableEq Image := by
  letI d2 : DecidableEq (List Bool × List Bool) := instDecidableEqProd
  letI d3 : DecidableEq (List Bool × List Bool × List Bool) := instDecidableEqProd
  letI d4 : DecidableEq (List Bool × List Bool × List Bool × List Bool) := instDecidableEqProd
  letI d5 : DecidableEq (List Bool × List Bool × List Bool × List Bool × List Bool) :=
    instDecidableEqProd
  exact instDecidableEqProd

def Fits (b : Widths) (v : Image) : Prop :=
  v.1.length ≤ b.1 ∧ v.2.1.length ≤ b.2.1 ∧ v.2.2.1.length ≤ b.2.2.1 ∧
  v.2.2.2.1.length ≤ b.2.2.2.1 ∧ v.2.2.2.2.1.length ≤ b.2.2.2.2.1 ∧
  v.2.2.2.2.2.length ≤ b.2.2.2.2.2

def catalogue (b : Widths) : List Image :=
  pairs (strings b.1) (pairs (strings b.2.1) (pairs (strings b.2.2.1)
    (pairs (strings b.2.2.2.1) (pairs (strings b.2.2.2.2.1) (strings b.2.2.2.2.2)))))

def slots (b : Widths) : Nat :=
  stringCapacity b.1 * (stringCapacity b.2.1 * (stringCapacity b.2.2.1 *
    (stringCapacity b.2.2.2.1 * (stringCapacity b.2.2.2.2.1 * stringCapacity b.2.2.2.2.2))))

def exponent (b : Widths) : Nat :=
  (b.1+1)+((b.2.1+1)+((b.2.2.1+1)+((b.2.2.2.1+1)+((b.2.2.2.2.1+1)+(b.2.2.2.2.2+1)))))

theorem catalogue_length (b : Widths) : (catalogue b).length = slots b := by
  simp [catalogue,pairs_length,strings_length,slots]

theorem fits_member (b : Widths) (v : Image) (h : Fits b v) : v ∈ catalogue b := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5⟩
  exact pairs_member _ _ _ _ (string_member _ _ h0)
    (pairs_member _ _ _ _ (string_member _ _ h1)
    (pairs_member _ _ _ _ (string_member _ _ h2)
    (pairs_member _ _ _ _ (string_member _ _ h3)
    (pairs_member _ _ _ _ (string_member _ _ h4) (string_member _ _ h5)))))

theorem slots_bound (b : Widths) : slots b ≤ 2^(exponent b) := by
  have h := Nat.mul_le_mul (stringCapacity_bound b.1)
    (Nat.mul_le_mul (stringCapacity_bound b.2.1)
    (Nat.mul_le_mul (stringCapacity_bound b.2.2.1)
    (Nat.mul_le_mul (stringCapacity_bound b.2.2.2.1)
    (Nat.mul_le_mul (stringCapacity_bound b.2.2.2.2.1) (stringCapacity_bound b.2.2.2.2.2)))))
  simpa [slots,exponent,Nat.pow_add] using h

/-- Fixed serialization of the COMPLETE reached configuration. This inverse is
not an assumed inverse from source histories: that distinctness is derived
from actual future observations. Decoding cannot take x/world as an argument. -/
structure Representation (candidate : ReadCandidate n C) where
  store : Config C → Image
  load : Image → Option (Config C)
  roundtrip : ∀ x, load (store (candidate.endpoint x)) = some (candidate.endpoint x)

theorem Representation.reflect {n : Nat} {C : Type} {c : ReadCandidate n C}
    (r : Representation c) (x y : Ports.Vec n)
    (h : r.store (c.endpoint x) = r.store (c.endpoint y)) : c.endpoint x = c.endpoint y := by
  have he := congrArg r.load h
  rw [r.roundtrip x,r.roundtrip y] at he
  exact Option.some.inj he

def Bounded (c : ReadCandidate n C) (r : Representation c) (b : Widths) : Prop :=
  ∀ x, Fits b (r.store (c.endpoint x))

/-- The proof counts all represented contenders, not an enumerated sample of
programs and not just the positive host's particular buffer representation. -/
theorem B3_T4_capacity (c : ReadCandidate n C) (r : Representation c)
    (hp : OnePass c) (hf : ReadFaithful c) (b : Widths) (hb : Bounded c r b) :
    2^n ≤ slots b := by
  have hi : Function.Injective (fun x => r.store (c.endpoint x)) := by
    intro x y h
    exact Predictive.B3_T4_endpoint_injective c hp hf (r.reflect x y h)
  have hc := image_count_bound (fun x => r.store (c.endpoint x)) hi (catalogue b)
    (fun x => fits_member b _ (hb x))
  simpa [catalogue_length] using hc

/-- Representation resource order remains coordinatewise; slots is merely a
monotone capacity bound, not a scalar price or claimed exchange rate. -/
def LE (a b : Widths) : Prop := a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧
  a.2.2.1 ≤ b.2.2.1 ∧ a.2.2.2.1 ≤ b.2.2.2.1 ∧
  a.2.2.2.2.1 ≤ b.2.2.2.2.1 ∧ a.2.2.2.2.2 ≤ b.2.2.2.2.2

theorem fits_mono (v : Image) (a b : Widths) (h : LE a b) (hf : Fits a v) : Fits b v := by
  rcases h with ⟨a0,a1,a2,a3,a4,a5⟩
  rcases hf with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨Nat.le_trans h0 a0,Nat.le_trans h1 a1,Nat.le_trans h2 a2,
    Nat.le_trans h3 a3,Nat.le_trans h4 a4,Nat.le_trans h5 a5⟩

end B3.Capacity
