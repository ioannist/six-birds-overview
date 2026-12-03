import Std
import Lean.Elab.Tactic.Omega

/-! B4 Phase 1. Independently typed operational data; no adequacy flags.
See references/PHASE_01_CITATIONS.md for inherited ownership. -/
namespace B4

inductive Fault where
  | unknownSource | sourcePermission | sourceUnavailable | unreleased | consumed
  | missingAnswer | regime | stalePackage | invalidState | unknownOperation
  | domain | authority | balance | badCode
  deriving DecidableEq, Repr

structure Key where
  source : Nat
  version : Nat
  deriving DecidableEq, Repr

inductive Slot where
  | sensor1 | sensor2 | premise
  deriving DecidableEq, Repr

def Slot.key : Slot → Key
  | .sensor1 => ⟨0,1⟩
  | .sensor2 => ⟨0,2⟩
  | .premise => ⟨1,1⟩

def resolve : Key → Option Slot
  | ⟨0,1⟩ => some .sensor1
  | ⟨0,2⟩ => some .sensor2
  | ⟨1,1⟩ => some .premise
  | _ => none

@[simp] theorem resolve_key (s : Slot) : resolve s.key = some s := by cases s <;> rfl

structure Mask where
  first : Bool := false
  second : Bool := false
  premise : Bool := false
  deriving DecidableEq, Repr

def Mask.get (m : Mask) : Slot → Bool
  | .sensor1 => m.first
  | .sensor2 => m.second
  | .premise => m.premise

def Mask.set (m : Mask) : Slot → Mask
  | .sensor1 => { m with first := true }
  | .sensor2 => { m with second := true }
  | .premise => { m with premise := true }

@[simp] theorem Mask.get_set (m : Mask) (k : Slot) : (m.set k).get k = true := by cases k <;> rfl

def Mask.Extends (m n : Mask) : Prop := ∀ k, m.get k = true → n.get k = true

theorem Mask.extends_refl (m : Mask) : m.Extends m := by intro k h; exact h

theorem Mask.extends_set (m : Mask) (s : Slot) : m.Extends (m.set s) := by
  intro k h; cases s <;> cases k <;> simp_all [get,set]

theorem Mask.extends_trans {a b c : Mask} (h : a.Extends b) (g : b.Extends c) : a.Extends c :=
  fun k hk => g k (h k hk)

structure Quote where
  apparatus : Nat := 0
  authorization : Nat := 0
  deriving DecidableEq, Repr

def Quote.add (a b : Quote) : Quote := ⟨a.apparatus+b.apparatus,a.authorization+b.authorization⟩
def Quote.Fits (c b : Quote) : Prop := c.apparatus ≤ b.apparatus ∧ c.authorization ≤ b.authorization
instance (c b : Quote) : Decidable (c.Fits b) := by
  unfold Quote.Fits
  infer_instance
def Quote.sub (b c : Quote) : Quote := ⟨b.apparatus-c.apparatus,b.authorization-c.authorization⟩

theorem Quote.debit_conservation (b c : Quote) (h : c.Fits b) : (b.sub c).add c = b := by
  cases b; cases c; simp_all [Fits,sub,add, Nat.sub_add_cancel]

structure Charge where
  apparatus : Nat := 0
  authorization : Nat := 0
  work : Nat := 0
  reads : Nat := 0
  deriving DecidableEq, Repr

def Charge.add (a b : Charge) : Charge :=
  ⟨a.apparatus+b.apparatus,a.authorization+b.authorization,a.work+b.work,a.reads+b.reads⟩
@[simp] theorem Charge.zero_add (a : Charge) : ({} : Charge).add a = a := by cases a <;> simp [add]
@[simp] theorem Charge.add_zero (a : Charge) : a.add {} = a := by cases a <;> simp [add]
theorem Charge.add_assoc (a b c : Charge) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [add,Nat.add_assoc]

inductive Kind where
  | sensor1 | sensor2 | inference
  deriving DecidableEq, Repr
inductive Mode where
  | base | sensor1 | sensor2 | licensed | goal
  deriving DecidableEq, Repr

def Kind.mode : Kind → Mode
  | .sensor1 => .sensor1
  | .sensor2 => .sensor2
  | .inference => .licensed

def Kind.slot : Kind → Slot
  | .sensor1 => .sensor1
  | .sensor2 => .sensor2
  | .inference => .premise

def Kind.bytes : Kind → List Nat
  | .sensor1 => [1,0]
  | .sensor2 => [1,1]
  | .inference => [2,0,1,2]

def modeKind : Mode → Option Kind
  | .sensor1 => some .sensor1
  | .sensor2 => some .sensor2
  | .licensed => some .inference
  | _ => none

@[simp] theorem modeKind_kind (k : Kind) : modeKind k.mode = some k := by cases k <;> rfl

def expectedBlob (m : Mode) : List Nat :=
  match modeKind m with | none => [] | some k => k.bytes

inductive Verb where
  | install (k : Kind) | decide | rollback
  deriving DecidableEq, Repr

structure Request where
  expected : Mode
  verb : Verb
  regime : Bool := false
  deriving DecidableEq, Repr

structure Rights where
  sensor : Bool := true
  inference : Bool := true
  execute : Bool := true
  rollback : Bool := true
  deriving DecidableEq, Repr

def Rights.allows (r : Rights) : Verb → Bool
  | .install .sensor1 | .install .sensor2 => r.sensor
  | .install .inference => r.inference
  | .decide => r.execute
  | .rollback => r.rollback

def tariff : Verb → Quote
  | .install .sensor1 | .install .sensor2 => ⟨2,0⟩
  | .install .inference => ⟨0,2⟩
  | .decide => ⟨0,0⟩
  | .rollback => ⟨1,1⟩

structure Live where
  mode : Mode := .base
  «public» : Bool := false
  decision : Option Bool := none
  blob : List Nat := []
  consumed : Mask := {}
  authority : Rights := {}
  regime : Bool := false
  credit : Option Quote := none
  deriving DecidableEq, Repr

def Live.WellFormed (s : Live) : Prop :=
  s.blob = expectedBlob s.mode ∧
  (match s.mode with | .goal => ∃ b, s.decision = some b | _ => s.decision = none)
instance (s : Live) : Decidable s.WellFormed := by
  unfold Live.WellFormed
  cases s.mode <;> infer_instance

def Live.debit (s : Live) (v : Verb) : Option Quote := s.credit.map fun b => b.sub (tariff v)

def Live.install (s : Live) (k : Kind) (actual : List Nat) : Live :=
  { s with mode:=k.mode, blob:=actual, decision:=none, credit:=s.debit (.install k) }

def Live.finish (s : Live) (b : Bool) (used : Mask) : Live :=
  { s with mode:=.goal, blob:=[], decision:=some b, consumed:=used, credit:=s.debit .decide }

def Live.rollback (s : Live) : Live :=
  { s with mode:=.base, blob:=[], decision:=none, credit:=s.debit .rollback }

theorem Live.install_wf (s : Live) (k : Kind) : (s.install k k.bytes).WellFormed := by
  cases k <;> simp [WellFormed,install,expectedBlob,modeKind,Kind.mode,Kind.bytes]
theorem Live.finish_wf (s : Live) (b : Bool) (u : Mask) : (s.finish b u).WellFormed := by
  simp [WellFormed,finish,expectedBlob,modeKind]
theorem Live.rollback_wf (s : Live) : s.rollback.WellFormed := by
  simp [WellFormed,rollback,expectedBlob,modeKind]
theorem Live.used_wf (s : Live) (u : Mask) (h : s.WellFormed) :
    ({s with consumed:=u} : Live).WellFormed := h

theorem rollback_preserves_consumed (s : Live) : s.rollback.consumed = s.consumed := rfl

inductive Output where
  | ack (verb : Verb) | bit (value : Bool)
  deriving DecidableEq, Repr

end B4
