import GeneratorCurrency.Core
import Mathlib.Data.Fintype.Card

namespace GeneratorCurrency

open FiniteRelational

/-- D3-T0.1a: on a finite relational structure, a preserving bijection
also preserves every relation in reverse. -/
theorem preserving_inverse {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteRelational X) (g : Equiv X X) (hg : P.Preserves g) :
    P.Preserves g.symm := by
  classical
  intro i xs hxs
  let f : {ys : Fin (P.arity i) → X // P.rel i ys} →
      {ys : Fin (P.arity i) → X // P.rel i ys} :=
    fun ys => ⟨g ∘ ys.1, hg i ys.1 ys.2⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have hv := congrArg Subtype.val h
    funext j
    exact g.injective (congrFun hv j)
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨ys, hys⟩ := hsurj ⟨xs, hxs⟩
  have hv : g ∘ ys.1 = xs := congrArg Subtype.val hys
  have heq : ys.1 = g.symm ∘ xs := by
    funext j
    have hj := congrFun hv j
    exact g.injective (by simpa [Function.comp_def] using congrArg g hj)
  rw [← heq]
  exact ys.2

/-- D3-T0.1a: preserving bijections form the audited symmetry subgroup. -/
def preservingGroup {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteRelational X) : Subgroup (Equiv.Perm X) where
  carrier := {g | P.Preserves g}
  one_mem' := by intro i xs h; simpa [FiniteRelational.Preserves] using h
  mul_mem' := by
    intro g h hg hh i xs hxs
    simpa [Equiv.Perm.mul_apply, Function.comp_def] using
      hg i (h ∘ xs) (hh i xs hxs)
  inv_mem' := by
    intro g hg
    exact preserving_inverse P g hg

/-- D3-T0.1a: every group member yields both audit receipts. -/
def preservingGroup.audit {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteRelational X) (g : preservingGroup P) : AuditedSymmetry P :=
  ⟨g.1, g.2, preserving_inverse P g.1 g.2⟩

/-- D3-T0.3: Cayley powers act on natural time. -/
theorem T0_3_natural_action {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) :
    (C.actionNat).run (1 + 1) =
      (C.actionNat).run 1 ∘ (C.actionNat).run 1 :=
  (C.actionNat).add 1 1

/-- D3-T0.3: a nonsingular numerator gives an integer-time action. -/
noncomputable def T0_3_integer_action {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) (hplus : (1 + (1 / 2 : ℚ) • C.A).det ≠ 0) :
    TemporalAction ℤ (n → ℚ) := C.actionInt hplus

end GeneratorCurrency
