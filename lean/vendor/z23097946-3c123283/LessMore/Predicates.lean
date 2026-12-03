import LessMore.Factorization

/-!
# LessMore.Predicates

Boolean definability through a lens, antitonicity under coarsening, and the
exact-capacity bijection with Boolean functions on the reachable image.
-/

namespace LessMore

open SixBirdsIII

/-- Compilation shim (Lean core has `Function.Injective` and `Function.Surjective`
but not `Function.Bijective`; this is Mathlib's definition verbatim, placed under
`LessMore` so the statement of `finite_capacity_bijection` is unchanged). -/
def Function.Bijective {α β : Sort _} (f : α → β) : Prop :=
  _root_.Function.Injective f ∧ _root_.Function.Surjective f

/-- Boolean predicates available through a lens. -/
def BoolDefinableBy {X Q : Type} (q : X → Q) (p : X → Bool) : Prop :=
  FactorsThrough q p

/-- The type of Boolean predicates available through `q`. -/
def DefinablePredicate {X Q : Type} (q : X → Q) : Type :=
  { p : X → Bool // BoolDefinableBy q p }

/-- Pull a Boolean predicate on the reachable image back to the carrier. -/
def encodePredicate {X Q : Type} (q : X → Q) :
    (ImageOf q → Bool) → DefinablePredicate q :=
  fun B => ⟨fun x => B (qImage q x), ⟨B, fun _ => rfl⟩⟩

/-- Different Boolean predicates on the reachable image have different pullbacks. -/
theorem encodePredicate_injective {X Q : Type} (q : X → Q) :
    Function.Injective (encodePredicate q) := by
  intro B B' h
  funext y
  rcases y.property with ⟨x, hx⟩
  have hValues :
      (fun z => B (qImage q z)) = (fun z => B' (qImage q z)) :=
    congrArg Subtype.val h
  have hxValue : B (qImage q x) = B' (qImage q x) :=
    congrFun hValues x
  have hy : qImage q x = y := by
    apply Subtype.ext
    exact hx
  calc
    B y = B (qImage q x) := by rw [hy]
    _ = B' (qImage q x) := hxValue
    _ = B' y := by rw [hy]

/-- Every Boolean predicate available through `q` is the pullback of one on the image. -/
theorem encodePredicate_surjective {X Q : Type} (q : X → Q) :
    Function.Surjective (encodePredicate q) := by
  intro p
  rcases p with ⟨p, hp⟩
  rcases hp with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  apply Subtype.ext
  funext x
  exact hB x

/-- Exact-capacity form: definable predicates are in bijection with Boolean
predicates on the reachable quotient image.  On a finite image of size `k`,
this type therefore has cardinality `2^k`. -/
theorem finite_capacity_bijection {X Q : Type} (q : X → Q) :
    Function.Bijective (encodePredicate q) := by
  exact ⟨encodePredicate_injective q, encodePredicate_surjective q⟩

/-- LDML-T2 antitonicity: a coarser lens supports no new Boolean predicates. -/
theorem definable_antitone {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂)
    (hcoarse : Coarsens q₁ q₂)
    (p : X → Bool) :
    BoolDefinableBy q₂ p → BoolDefinableBy q₁ p := by
  exact factorsThrough_of_coarsens q₁ q₂ p hcoarse

/-- A genuine merge produces an explicit predicate lost by the coarser lens. -/
theorem genuine_merge_has_lost_predicate {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂)
    (x x' : X)
    (hcoarseFiber : q₂ x = q₂ x')
    (hfineSplit : q₁ x ≠ q₁ x') :
    ∃ p : X → Bool,
      BoolDefinableBy q₁ p ∧ ¬ BoolDefinableBy q₂ p := by
  classical
  let p : X → Bool := fun z => if q₁ z = q₁ x then true else false
  refine ⟨p, ?_, ?_⟩
  · refine ⟨fun y => if y.val = q₁ x then true else false, ?_⟩
    intro z
    rfl
  · intro hp
    have hconstant : FiberConstant q₂ p :=
      factorsThrough_implies_fiberConstant q₂ p hp
    have hsame : p x = p x' := hconstant x x' hcoarseFiber
    have hxValue : p x = true := by simp [p]
    have hx'Value : p x' = false := by simp [p, Ne.symm hfineSplit]
    rw [hxValue, hx'Value] at hsame
    contradiction

/-- Strictness characterization: under a declared coarsening, strict predicate
loss occurs exactly when the coarser lens merges a pair still split by the
finer lens. -/
theorem proper_definable_inclusion_iff_genuine_merge {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂)
    (hcoarse : Coarsens q₁ q₂) :
    (∃ p : X → Bool,
        BoolDefinableBy q₁ p ∧ ¬ BoolDefinableBy q₂ p) ↔
      ∃ x x' : X, q₂ x = q₂ x' ∧ q₁ x ≠ q₁ x' := by
  constructor
  · rintro ⟨p, hpFine, hpNotCoarse⟩
    apply Classical.byContradiction
    intro hNoMerge
    have hReverseKernel : KernelRefines q₂ q₁ := by
      intro x x' hq₂
      apply Classical.byContradiction
      intro hq₁
      exact hNoMerge ⟨x, x', hq₂, hq₁⟩
    have hpFineConstant : FiberConstant q₁ p :=
      factorsThrough_implies_fiberConstant q₁ p hpFine
    have hpCoarseConstant : FiberConstant q₂ p := by
      intro x x' hq₂
      exact hpFineConstant x x' (hReverseKernel x x' hq₂)
    exact hpNotCoarse (fiberConstant_implies_factorsThrough q₂ p hpCoarseConstant)
  · rintro ⟨x, x', hq₂, hq₁⟩
    exact genuine_merge_has_lost_predicate q₁ q₂ x x' hq₂ hq₁

end LessMore
