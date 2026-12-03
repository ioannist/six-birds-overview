import B3.Capacity.Codec

/-! B3-T5. Nonexistence of a common finite information envelope. Each n may
choose its own carrier, handler and causal compilation. No uniform optimal
selector or effective-undecidability conclusion is asserted. -/
namespace B3.Uniform
open Residual Capacity

theorem pow_positive (n : Nat) : 0 < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem pow_step (n : Nat) : 2^n < 2^(n+1) := by
  have hp := pow_positive n
  rw [Nat.pow_succ]
  omega

def obstructionStage (b : Widths) := exponent b + 1

theorem stage_exceeds (b : Widths) : slots b < 2^(obstructionStage b) :=
  Nat.lt_of_le_of_lt (slots_bound b) (pow_step (exponent b))

theorem B3_T5_bounded_impossible (c : ReadCandidate n C) (r : Representation c)
    (b : Widths) (hcap : slots b < 2^n) :
    ¬ (OnePass c ∧ ReadFaithful c ∧ Bounded c r b) := by
  rintro ⟨hp,hf,hb⟩
  have hh := B3_T4_capacity c r hp hf b hb
  exact Nat.not_lt_of_ge hh hcap

/-- Uniform in the contender itself: not a claim about one costly host. -/
theorem B3_T5_uniform (b : Widths) :
    ∃ n, ∀ (C : Type) (c : ReadCandidate n C) (r : Representation c),
      ¬ (OnePass c ∧ ReadFaithful c ∧ Bounded c r b) := by
  refine ⟨obstructionStage b, ?_⟩
  intro C c r
  exact B3_T5_bounded_impossible c r b (stage_exceeds b)

/-- Any richer cost box inducing these finite lane bounds is also obstructed.
The implication into a capacity envelope is an explicit resource-model bridge;
the numerical bound was constructed above rather than assumed. -/
theorem resource_box_obstructed (B : Type) (width : B → Widths)
    (priceOK : (n : Nat) → (C : Type) → (c : ReadCandidate n C) → Representation c → B → Prop)
    (hwidth : ∀ n C c r b, priceOK n C c r b → Bounded c r (width b)) (b : B) :
    ∃ n, ∀ C (c : ReadCandidate n C) (r : Representation c),
      ¬ (OnePass c ∧ ReadFaithful c ∧ priceOK n C c r b) := by
  obtain ⟨n,hn⟩ := B3_T5_uniform (width b)
  refine ⟨n,?_⟩
  intro C c r h
  exact hn C c r ⟨h.1,h.2.1,hwidth n C c r b h.2.2⟩

/-- Independently certified future read behavior forces exactly 2^n source
classes. The list has no repetitions and covers all source vectors. -/
theorem B3_T5_required_classes (n : Nat) :
    Counting.Distinct (Counting.vectors n) ∧
    (Counting.vectors n).length = 2^n ∧
    (∀ x : Ports.Vec n, x ∈ Counting.vectors n) ∧
    (∀ x y : Ports.Vec n, Predictive.Equivalent Ports.read x y ↔ x = y) :=
  ⟨Counting.vectors_distinct n,Counting.vectors_length n,
    Counting.vector_member, Predictive.read_equivalence⟩

end B3.Uniform
