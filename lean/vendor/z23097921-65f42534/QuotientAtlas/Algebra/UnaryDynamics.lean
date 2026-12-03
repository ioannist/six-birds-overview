import QuotientAtlas.Algebra.Congruence
import QuotientAtlas.Core.Quotient
import LessMore.Dynamics.StableEquiv

/-!
# QuotientAtlas.Algebra.UnaryDynamics

For a single endomap, algebraic congruence, deterministic stability, and exact
quotient dynamics are the same condition once the carrier equivalence is fixed.
-/

namespace QuotientAtlas

universe u

namespace Algebra

/-- One unary operation symbol. -/
inductive UnaryOp where
  | step
  deriving DecidableEq

/-- Signature with one unary operation. -/
def unarySignature : Signature where
  Op := UnaryOp
  arity := fun _ => 1

/-- Regard an endomap as a unary algebra. -/
def unaryAlgebra {X : Type u} (F : X → X) : Alg unarySignature X where
  interp := fun _ xs => F (xs (0 : Fin 1))

/-- Compatibility of an equivalence with the unary operation. -/
def IsUnaryCongruence {X : Type u} (F : X → X) (R : Setoid X) : Prop :=
  ∀ ⦃x y : X⦄, R.r x y → R.r (F x) (F y)

/-- Unary compatibility is definitionally deterministic stability. -/
theorem unaryCongruence_iff_stable {X : Type} (F : X → X) (R : Setoid X) :
    IsUnaryCongruence F R ↔ LessMore.Dynamics.FStable F R.r := by
  rfl

/-- Build the actual universal-algebra congruence from unary stability. -/
def algebraicUnaryCongruence {X : Type u} (F : X → X) (R : Setoid X)
    (h : IsUnaryCongruence F R) : AlgebraicCongruence (unaryAlgebra F) where
  rel := R.r
  iseqv := R.iseqv
  compatible := by
    intro o xs ys hxy
    cases o
    exact h (hxy (0 : Fin 1))

/-- Every congruence of the unary algebra supplies deterministic stability. -/
theorem stable_of_algebraicUnaryCongruence {X : Type} (F : X → X)
    (C : AlgebraicCongruence (unaryAlgebra F)) :
    LessMore.Dynamics.FStable F C.rel := by
  intro x y hxy
  have h := C.compatible UnaryOp.step (fun _ => x) (fun _ => y) (fun _ => hxy)
  exact h

end Algebra

/-- A genuine induced map on the setoid quotient, commuting with the class map. -/
def ExactQuotientDynamics {X : Type u} (R : Setoid X) (F : X → X) : Prop :=
  ∃ Fbar : Quotient R → Quotient R,
    ∀ x : X, Fbar (Quotient.mk R x) = Quotient.mk R (F x)

/-- Stability constructs exact quotient dynamics. -/
theorem exactQuotientDynamics_of_stable {X : Type} (R : Setoid X)
    (F : X → X) (hStable : LessMore.Dynamics.FStable F R.r) :
    ExactQuotientDynamics R F := by
  let Fbar : Quotient R → Quotient R :=
    Quotient.lift (fun x => Quotient.mk R (F x))
      (fun _ _ h => Quotient.sound (hStable h))
  exact ⟨Fbar, fun _ => rfl⟩

/-- Exact quotient dynamics forces stability of the quotient relation. -/
theorem stable_of_exactQuotientDynamics {X : Type} (R : Setoid X)
    (F : X → X) :
    ExactQuotientDynamics R F → LessMore.Dynamics.FStable F R.r := by
  rintro ⟨Fbar, hcomm⟩ x y hxy
  apply Quotient.exact
  calc
    Quotient.mk R (F x) = Fbar (Quotient.mk R x) := (hcomm x).symm
    _ = Fbar (Quotient.mk R y) := by rw [Quotient.sound hxy]
    _ = Quotient.mk R (F y) := hcomm y

/-- Deterministic stability and induced quotient dynamics are equivalent. -/
theorem stable_iff_exactQuotientDynamics {X : Type} (R : Setoid X)
    (F : X → X) :
    LessMore.Dynamics.FStable F R.r ↔ ExactQuotientDynamics R F := by
  exact ⟨exactQuotientDynamics_of_stable R F,
    stable_of_exactQuotientDynamics R F⟩

/-- QAT-T2: the unary-algebra, relation-stability, and quotient-dynamics views
are equivalent. -/
theorem QAT_T2_congruence_deterministic_descent_equivalence
    {X : Type} (R : Setoid X) (F : X → X) :
    (Algebra.IsUnaryCongruence F R ↔ LessMore.Dynamics.FStable F R.r) ∧
      (LessMore.Dynamics.FStable F R.r ↔ ExactQuotientDynamics R F) := by
  exact ⟨Algebra.unaryCongruence_iff_stable F R,
    stable_iff_exactQuotientDynamics R F⟩

end QuotientAtlas
