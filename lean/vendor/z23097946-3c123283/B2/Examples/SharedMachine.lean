import B2.Induce
import B2.Language
import Lean.Elab.Tactic.Omega

/-! Reference specification only, not the Phase 2 stored-table interpreter.
P13 B3 owns switch, mode-controlled advance, and the involutive encoding.
B2 adds guard (defined iff the bit is true) and an eight-state duplicate carrier. -/
namespace B2.Examples.Shared

def signature : Signature := ⟨3, 2, fun _ => 2⟩
abbrev State := Fin 4
abbrev RawState := Fin 8

def unpack (x : State) : Bool × Bool :=
  (decide (2 ≤ x.val), decide (x.val % 2 = 1))

def pack (m b : Bool) : State :=
  if m then (if b then 3 else 2) else (if b then 1 else 0)

def bxor (m b : Bool) : Bool := if m then !b else b

def boolValue (b : Bool) : Fin 2 := if b then 1 else 0

/-- Command IDs: 0 switch, 1 advance, 2 guard. -/
def spec : System signature State where
  step := fun a x =>
    let (m, b) := unpack x
    if a.val = 0 then some (pack (!m) b)
    else if a.val = 1 then some (pack m (bxor m b))
    else if b then some x else none
  read := fun i x => boolValue (if i.val = 0 then (unpack x).1 else (unpack x).2)

def encode (x : State) : State := pack (bxor (unpack x).1 (unpack x).2) (unpack x).2

theorem pack_unpack : ∀ x : State, pack (unpack x).1 (unpack x).2 = x := by decide

theorem encode_involutive : ∀ x : State, encode (encode x) = x := by decide

theorem encoding_nonidentity : encode 1 = 3 ∧ encode 3 = 1 := by decide

def q (x : RawState) : State := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩

def retainHidden (raw : RawState) (x : State) : RawState :=
  ⟨x.val + (if raw.val < 4 then 0 else 4), by
    have h := x.isLt
    split <;> omega⟩

def duplicate : System signature RawState where
  step := fun a x => (spec.step a (q x)).map (retainHidden x)
  read := fun i x => spec.read i (q x)

theorem duplicate_gates : Induction.Gates duplicate q := by
  constructor
  · decide
  · decide

theorem duplicate_induction_succeeds :
    (Induction.induce (finCarrier 8) duplicate q).succeeded = true :=
  (Induction.B2_T1_induce (finCarrier 8) duplicate q).mpr duplicate_gates

theorem reference_word :
    run spec [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] 0 = some 3 := by decide

theorem guard_is_partial :
    spec.step ⟨2, by decide⟩ 0 = none ∧ spec.step ⟨2, by decide⟩ 1 = some 1 := by decide

theorem failed_read_is_not_default :
    ¬ Sat spec 0 (.readEq [⟨2, by decide⟩] ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  simp [Sat, run, spec, unpack]

end B2.Examples.Shared
