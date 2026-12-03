import B2.History

/-! Evidence normalization after independently defined predicates. Boolean
availability means evidence was supplied; it is NOT the truth of a proposition.
A checked finite test or an already proved constructive lemma supplies the
actual decision. No general decidability of arbitrary semantic predicates is
claimed. The raw meanings and concrete checkers live in Receipt.Pipeline. -/
namespace B2.Receipt

inductive Slot where
  | genesis | validity | realization | execution | application | history
  deriving DecidableEq, Repr

def slots : List Slot := [.genesis,.validity,.realization,.execution,.application,.history]

inductive Status where
  | supported | refuted | missing
  deriving DecidableEq, Repr

inductive Evidence (P : Prop) : Type where
  | support (proof : P)
  | refute (proof : ¬ P)
  | missing

def Evidence.status {P : Prop} : Evidence P → Status
  | .support _ => .supported
  | .refute _ => .refuted
  | .missing => .missing

def inspect (P : Prop) (available : Bool) (decision : Decidable P) : Evidence P :=
  if available then
    match decision with
    | .isTrue h => .support h
    | .isFalse h => .refute h
  else .missing

theorem inspect_supported (P : Prop) (a : Bool) (d : Decidable P) :
    (inspect P a d).status = .supported ↔ a = true ∧ P := by
  cases a <;> cases d <;> simp_all [inspect,Evidence.status]

theorem inspect_refuted (P : Prop) (a : Bool) (d : Decidable P) :
    (inspect P a d).status = .refuted ↔ a = true ∧ ¬ P := by
  cases a <;> cases d <;> simp_all [inspect,Evidence.status]

theorem inspect_missing (P : Prop) (a : Bool) (d : Decidable P) :
    (inspect P a d).status = .missing ↔ a = false := by
  cases a <;> cases d <;> simp_all [inspect,Evidence.status]

structure CheckedTest (P : Prop) where
  value : Bool
  correct : value = true ↔ P

def CheckedTest.decision {P : Prop} (t : CheckedTest P) : Decidable P :=
  if h : t.value = true then .isTrue (t.correct.mp h)
  else .isFalse (fun hp => h (t.correct.mpr hp))

def proofTest {P : Prop} (h : P) : CheckedTest P := ⟨true,⟨fun _ => h,fun _ => rfl⟩⟩

def decidableTest (P : Prop) [Decidable P] : CheckedTest P := ⟨decide P,by simp⟩

/-- Rejection carries an actual failure of binding. Even a supported coordinate
in an unrelated packet cannot make an unbound packet grade-meeting. -/
inductive Result (Bound : Prop) (Meaning : Slot → Prop) : Type where
  | rejected (notBound : ¬ Bound)
  | accepted (bound : Bound) (evidence : (s : Slot) → Evidence (Meaning s))

def normalize (Bound : Prop) (Meaning : Slot → Prop) (available : Slot → Bool)
    (binding : CheckedTest Bound) (checks : (s : Slot) → CheckedTest (Meaning s)) : Result Bound Meaning :=
  match binding.decision with
  | .isFalse h => .rejected h
  | .isTrue h => .accepted h (fun s => inspect (Meaning s) (available s) (checks s).decision)

def Result.Accepts {B : Prop} {M : Slot → Prop} : Result B M → Prop
  | .rejected _ => False
  | .accepted _ _ => True

def Result.Meets {B : Prop} {M : Slot → Prop} (requested : List Slot) : Result B M → Prop
  | .rejected _ => False
  | .accepted _ es => ∀ s, s ∈ requested → (es s).status = .supported

def RawMeets (B : Prop) (M : Slot → Prop) (available : Slot → Bool) (requested : List Slot) : Prop :=
  B ∧ ∀ s, s ∈ requested → available s = true ∧ M s

/-- Sound and complete for independently checked binding, including packets
with honest missing/refuted coordinates. Acceptance is not full realization. -/
theorem B2_T6_accepts (B : Prop) (M : Slot → Prop) (available : Slot → Bool)
    (binding : CheckedTest B) (checks : (s : Slot) → CheckedTest (M s)) :
    (normalize B M available binding checks).Accepts ↔ B := by
  unfold normalize
  cases binding.decision with
  | isTrue h => simp [Result.Accepts,h]
  | isFalse h => simp [Result.Accepts,h]

/-- Grade success reflects supplied evidence AND raw meaning for the same
packet; an absent application certificate does not turn into target truth. -/
theorem B2_T6_grade (B : Prop) (M : Slot → Prop) (available : Slot → Bool)
    (binding : CheckedTest B) (checks : (s : Slot) → CheckedTest (M s)) (requested : List Slot) :
    (normalize B M available binding checks).Meets requested ↔ RawMeets B M available requested := by
  unfold normalize
  cases binding.decision with
  | isTrue h => simp [Result.Meets,RawMeets,h,inspect_supported]
  | isFalse h => simp [Result.Meets,RawMeets,h]

/-- A finite negative or missing residual is not an unresolved research proof.
These equivalences identify exactly what each residual asserts. -/
theorem B2_T6_residuals (P : Prop) (a : Bool) (d : Decidable P) :
    ((inspect P a d).status = .refuted ↔ a = true ∧ ¬ P) ∧
    ((inspect P a d).status = .missing ↔ a = false) :=
  ⟨inspect_refuted P a d,inspect_missing P a d⟩

end B2.Receipt
