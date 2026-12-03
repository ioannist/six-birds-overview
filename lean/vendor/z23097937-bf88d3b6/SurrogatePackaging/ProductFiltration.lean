import SurrogatePackaging.MatrixSupport

namespace SurrogatePackaging.MatrixSupport
noncomputable section
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
variable {X : Type} [Fintype X] [DecidableEq X]

/-- k=0 is the scalar span of I, NOT the whole diagonal space.
For positive k the recursion is the span of products of exactly k generators. -/
def productLength (T : Tolerance X) : ℕ → Submodule ℂ (Mat X)
  | 0 => Submodule.span ℂ {1}
  | 1 => support T.r
  | n+2 => productSpan (productLength T (n+1)) (support T.r)

theorem productLength_positive (T : Tolerance X) (n : ℕ) :
    productLength T (n+1) = support (Steps T.r (n+1)) := by
  induction n with
  | zero =>
    change support T.r = support (Steps T.r 1)
    congr 1; funext x y; exact propext Steps.one_iff.symm
  | succ n ih =>
    rw [productLength, ih, product_support]
    congr 1
    funext x y
    apply propext
    simpa [Steps.one_iff] using (Steps.add_iff (r := T.r) (m := n+1) (n := 1) (x := x) (z := y)).symm

def componentRelation (T : Tolerance X) : BinaryRelation X :=
  fun x y => componentProjection T x = componentProjection T y

@[simp] theorem componentRelation_iff (T : Tolerance X) (x y : X) :
    componentRelation T x y ↔ (QuotientAtlas.Tolerance.ExactRepair T).r x y :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem componentRelation_iff_steps (T : Tolerance X) (x y : X) :
    componentRelation T x y ↔ ∃ n, Steps T.r n x y := by
  rw [componentRelation_iff, QuotientAtlas.Tolerance.exactRepair_iff_path]
  constructor
  · exact p3Path_has_steps
  · rintro ⟨n,h⟩; exact h.toP3Path

def componentAlgebra (T : Tolerance X) : Subalgebra ℂ (Mat X) where
  carrier := support (componentRelation T)
  zero_mem' := (support _).zero_mem
  add_mem' := (support _).add_mem
  one_mem' := by
    intro i j h
    have hij : i ≠ j := by intro he; subst j; exact h rfl
    simp [Matrix.one_apply, hij]
  mul_mem' := by
    intro A B hA hB
    exact (multiplicationClosed_iff_transitive _).mpr (by intro x y z hxy hyz; exact hxy.trans hyz) A hA B hB
  algebraMap_mem' a := by
    intro i j h
    have hij : i ≠ j := by intro he; subst j; exact h rfl
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hij]

/-- Algebraic generation. In finite dimension the resulting *-closed algebra is
also norm closed; no abstract C*-envelope universal property is invoked. -/
def generatedAlgebra (T : Tolerance X) : Subalgebra ℂ (Mat X) :=
  Algebra.adjoin ℂ (support T.r : Set (Mat X))

theorem unit_mem_generated_of_path (T : Tolerance X) {x y : X}
    (p : QuotientAtlas.Tolerance.Path T x y) : unit x y ∈ generatedAlgebra T := by
  induction p with
  | refl x => exact Algebra.subset_adjoin (unit_mem (T.refl x))
  | edge h => exact Algebra.subset_adjoin (unit_mem h)
  | @trans x y z p q hp hq =>
    have h := (generatedAlgebra T).mul_mem hp hq
    simpa using h

theorem generatedAlgebra_eq_components (T : Tolerance X) :
    generatedAlgebra T = componentAlgebra T := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    exact support_mono (fun x y h => Quotient.sound
      (QuotientAtlas.Tolerance.path_implies_exactRepair
        (QuotientAtlas.Tolerance.Path.edge h)))
  · intro A hA
    have hs : support (componentRelation T) ≤ (generatedAlgebra T).toSubmodule := by
      rw [support_eq_span]
      apply Submodule.span_le.mpr
      rintro M ⟨x,y,h,rfl⟩
      exact unit_mem_generated_of_path T
        (QuotientAtlas.Tolerance.exactRepair_implies_path (Quotient.exact h))
    exact hs hA

theorem componentAlgebra_adjoint (T : Tolerance X) {A : Mat X}
    (hA : A ∈ componentAlgebra T) : A.conjTranspose ∈ componentAlgebra T := by
  intro i j h
  simp [Matrix.conjTranspose_apply, hA j i (fun hh => h hh.symm)]

theorem generatedAlgebra_adjoint (T : Tolerance X) {A : Mat X}
    (hA : A ∈ generatedAlgebra T) : A.conjTranspose ∈ generatedAlgebra T := by
  rw [generatedAlgebra_eq_components] at hA ⊢
  exact componentAlgebra_adjoint T hA

theorem productLength_le_components (T : Tolerance X) (n : ℕ) :
    productLength T (n+1) ≤ (componentAlgebra T).toSubmodule := by
  rw [productLength_positive]
  exact support_mono (fun x y p =>
    (componentRelation_iff_steps T x y).mpr ⟨n+1,p⟩)

theorem productLength_monotone (T : Tolerance X) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) : productLength T m ≤ productLength T n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hm hmn))
  rw [productLength_positive, productLength_positive]
  exact support_mono (fun _ _ h => Steps.monotone_length hmn h)

theorem transitive_generated_recovery (T : Tolerance X) (ht : Transitive T.r) :
    (generatedAlgebra T).toSubmodule = support T.r := by
  rw [generatedAlgebra_eq_components]
  apply Submodule.ext; intro A
  change A ∈ support (componentRelation T) ↔ A ∈ support T.r
  have hr : componentRelation T = T.r := by
    funext x y; apply propext
    exact (componentRelation_iff T x y).trans (Paper3.exact_recovery T ht x y)
  rw [hr]

end
end SurrogatePackaging.MatrixSupport
