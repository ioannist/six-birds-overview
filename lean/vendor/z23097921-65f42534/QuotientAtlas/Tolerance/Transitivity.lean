import QuotientAtlas.Tolerance.Basic

/-! Transitivity defects and the exact equivalence/tolerance boundary. -/

namespace QuotientAtlas.Tolerance

/-- Every equivalence relation is, after forgetting transitivity, a tolerance. -/
theorem equivalence_is_tolerance {X : Type} (S : Setoid X) :
    IsTransitive (ofSetoid S) :=
  fun _ _ _ hxy hyz => S.iseqv.trans hxy hyz
/-- A transitivity defect refutes transitivity. -/
theorem defect_implies_not_transitive {X : Type} {T : ToleranceRel X}
    (d : TransitivityDefect T) : ¬ IsTransitive T := by
  intro h
  exact d.not_left_right (h d.left_middle d.middle_right)

/-- In a tolerance, the three entries of a transitivity defect are distinct. -/
theorem defect_points_distinct {X : Type} {T : ToleranceRel X}
    (d : TransitivityDefect T) :
    d.left ≠ d.middle ∧ d.middle ≠ d.right ∧ d.left ≠ d.right := by
  constructor
  · intro h
    apply d.not_left_right
    simpa [h] using d.middle_right
  constructor
  · intro h
    apply d.not_left_right
    simpa [h] using d.left_middle
  · intro h
    apply d.not_left_right
    simpa [h] using T.refl d.right

end QuotientAtlas.Tolerance
