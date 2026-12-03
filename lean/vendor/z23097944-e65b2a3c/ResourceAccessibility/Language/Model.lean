import ResourceAccessibility.Language.Contracts

namespace ResourceAccessibility.Language

open ExecutableModel

/-- The code type of one executable model. -/
abbrev Code {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) := M.Code

/-- The evaluator type carried by one executable model. -/
abbrev Evaluator {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) :=
  Oracle → M.Code → Input → Option (Output × M.Trace)

/-- Public alias for a chosen total program denotation. -/
abbrev ProgramDenotation {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) (o : Oracle) (p : M.Code) :=
  ExecutableModel.ProgramDenotation M o p

/-- Totality is witnessed by an explicit denotation and one trace per input. -/
def TotalOnInput {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) (o : Oracle) (p : M.Code) : Prop :=
  Nonempty (ProgramDenotation M o p)

/-- Totality on the reached/public input type. -/
def TotalOnReached {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) (o : Oracle) (p : M.Code) : Prop :=
  TotalOnInput M o p

/-- A model computes a declared total function when it has a denotation with
that function. -/
def Computes {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) (o : Oracle) (p : M.Code)
    (f : Input → Output) : Prop :=
  ∃ d : ProgramDenotation M o p, d.function = f

/-- A finite-cost run is a total denotation with a uniform operational bound. -/
structure FiniteCostRun {Input Output Oracle : Type}
    (M : ExecutableModel Input Output Oracle) (o : Oracle) (p : M.Code) where
  denotation : ProgramDenotation M o p
  bound : ProgramResourceBound M o p denotation

end ResourceAccessibility.Language
