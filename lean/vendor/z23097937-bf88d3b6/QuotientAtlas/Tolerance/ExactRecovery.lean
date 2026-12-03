import QuotientAtlas.Tolerance.ConnectedCollapse

/-! Exact recovery when the tolerance was already transitive. -/

namespace QuotientAtlas.Tolerance

/-- A transitive tolerance is unchanged by exact repair. -/
theorem exactRepair_iff_original_of_transitive {X : Type}
    (T : ToleranceRel X) (hT : IsTransitive T) (x y : X) :
    (ExactRepair T).r x y ↔ T.r x y := by
  constructor
  · intro hxy
    exact QuotientAtlas.equivalenceClosure_minimal T.r (toSetoid T hT)
      (fun _ _ h => h) hxy
  · exact tolerance_le_exactRepair T

/-- Setoid-level exact recovery. -/
theorem exactRepair_refines_original_of_transitive {X : Type}
    (T : ToleranceRel X) (hT : IsTransitive T) :
    QuotientAtlas.SetoidRefines (ExactRepair T) (toSetoid T hT) := by
  intro x y hxy
  exact (exactRepair_iff_original_of_transitive T hT x y).1 hxy

/-- QAT-T13 principal kernel-realizability boundary. -/
theorem QAT_T13_kernel_realizable_iff_transitive {X : Type}
    (T : ToleranceRel X) : KernelRealizable T ↔ IsTransitive T :=
  kernelRealizable_iff_transitive T

/-- QAT-T13 principal path/repair normal form. -/
theorem QAT_T13_exact_repair_iff_finite_path {X : Type}
    (T : ToleranceRel X) (x y : X) :
    (ExactRepair T).r x y ↔ Path T x y :=
  exactRepair_iff_path T x y

/-- QAT-T13 connected-collapse theorem. -/
theorem QAT_T13_connected_tolerance_collapses {X : Type}
    (T : ToleranceRel X) (hconn : Connected T) :
    Subsingleton (ExactQuotient T) :=
  connected_exactQuotient_subsingleton hconn

/-- QAT-T13 exact-recovery theorem. -/
theorem QAT_T13_transitive_tolerance_recovered {X : Type}
    (T : ToleranceRel X) (hT : IsTransitive T) (x y : X) :
    (ExactRepair T).r x y ↔ T.r x y :=
  exactRepair_iff_original_of_transitive T hT x y

end QuotientAtlas.Tolerance
