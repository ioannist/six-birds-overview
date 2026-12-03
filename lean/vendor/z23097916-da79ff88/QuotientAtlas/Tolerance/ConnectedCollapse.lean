import QuotientAtlas.Tolerance.EquivalenceClosure

/-! Connected tolerances have total equivalence closure. -/

namespace QuotientAtlas.Tolerance

/-- Connectedness makes the exact repaired relation total. -/
theorem connected_exactRepair_total {X : Type} {T : ToleranceRel X}
    (hconn : Connected T) (x y : X) : (ExactRepair T).r x y := by
  exact (exactRepair_iff_path T x y).2 (hconn x y)

/-- All canonical exact-repair classes coincide under connectedness. -/
theorem connected_exactRepairMap_constant {X : Type} {T : ToleranceRel X}
    (hconn : Connected T) (x y : X) :
    exactRepairMap T x = exactRepairMap T y := by
  exact Quotient.sound (connected_exactRepair_total hconn x y)

/-- The repaired quotient has at most one class. -/
theorem connected_exactQuotient_subsingleton {X : Type} {T : ToleranceRel X}
    (hconn : Connected T) : Subsingleton (ExactQuotient T) := by
  constructor
  intro a b
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  exact connected_exactRepairMap_constant hconn x y

/-- Totality of the repaired relation is equivalent to graph connectedness. -/
theorem exactRepair_total_iff_connected {X : Type} (T : ToleranceRel X) :
    (∀ x y : X, (ExactRepair T).r x y) ↔ Connected T := by
  constructor
  · intro h x y
    exact (exactRepair_iff_path T x y).1 (h x y)
  · intro h x y
    exact connected_exactRepair_total h x y

end QuotientAtlas.Tolerance
