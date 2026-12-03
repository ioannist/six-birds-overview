import Mathlib

/-! P15-T1: semantic boundary objects are not entire inhabited packages.
Metadata identifies an interpretation scope; no Boolean field certifies adequacy.
The selected concrete model has finite boundary carriers, not finite histories. -/
namespace P15

structure Boundary where
  package : String
  port : String
  regime : String
  cardinality : Nat
  deriving DecidableEq, Repr

abbrev Boundary.Carrier (b : Boundary) := Fin b.cardinality

structure PackagePresentation where
  name : String
  revision : Nat
  states : Nat
  boundary : Boundary
  publicReadout : Fin states → boundary.Carrier
  operations : Nat
  admits : Fin states → Fin operations → Bool

/-- A presentation alone need not have a possible initial state. -/
structure Initialized (p : PackagePresentation) where
  state : Fin p.states
  initialCondition : Fin p.states → Prop
  admitted : initialCondition state

theorem P15_T1_initialized_nonempty (p : PackagePresentation) (i : Initialized p) :
    Nonempty (Fin p.states) := ⟨i.state⟩

theorem P15_T1_empty_not_initialized (p : PackagePresentation) (h : p.states=0) :
    ¬ Nonempty (Initialized p) := by
  rintro ⟨i⟩
  have hi := i.state.isLt
  omega

/-- Explicit access to a selected boundary is different from full-state access. -/
structure Exposure (p : PackagePresentation) (b : Boundary) where
  read : Fin p.states → b.Carrier
  admitsRead : Fin p.states → Prop

end P15
