import QuotientAtlas.Core.Refinement

/-!
# QuotientAtlas.Core.CommonRefinement

The pair lens is the meet in the frozen fine-to-coarse order.  Its reached
image can be a proper subset of the ambient Cartesian product.
-/

namespace QuotientAtlas

universe u v w

/-- The reached pair map into the product of the two reached images. -/
def reachedPairMap {X : Type} {Q : Type} {R : Type}
    (q : Lens X Q) (r : Lens X R) : X → Reached q × Reached r :=
  fun x => (reachedValue q x, reachedValue r x)

/-- Exact condition for the reached pair image to fill the product of reached images. -/
def JointlyReachable {X : Type} {Q : Type} {R : Type}
    (q : Lens X Q) (r : Lens X R) : Prop :=
  Function.Surjective (reachedPairMap q r)

/-- Compatibility spelling of the pair-kernel intersection theorem. -/
theorem pairLens_kernel_iff {X : Type} {Q : Type} {R : Type}
    (q : Lens X Q) (r : Lens X R) (x y : X) :
    KernelRel (pairLens q r) x y ↔ KernelRel q x y ∧ KernelRel r x y :=
  pairLens_eq_iff q r x y

/-- Compatibility spelling of the pair-lens universal property. -/
theorem pairLens_greatest_lower_bound {X : Type} {Q : Type}
    {R : Type} {S : Type}
    (q : Lens X Q) (r : Lens X R) (s : Lens X S)
    (hsq : Refines s q) (hsr : Refines s r) :
    Refines s (pairLens q r) :=
  pairLens_universal s q r hsq hsr

/-- QAT-T1 meet normal form in the fine-to-coarse order. -/
theorem pairLens_meet_normal_form {X : Type} {Q : Type} {R : Type}
    (q : Lens X Q) (r : Lens X R) :
    Refines (pairLens q r) q ∧
      Refines (pairLens q r) r ∧
        ∀ {S : Type} (s : Lens X S),
          Refines s q → Refines s r → Refines s (pairLens q r) := by
  exact ⟨pairLens_refines_left q r, pairLens_refines_right q r,
    fun s hsq hsr => pairLens_greatest_lower_bound q r s hsq hsr⟩

end QuotientAtlas
