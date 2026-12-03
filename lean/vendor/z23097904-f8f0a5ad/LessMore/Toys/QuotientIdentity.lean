import LessMore.Algebra.QuotientLaws

/-!
# LessMore.Toys.QuotientIdentity

Exact finite witnesses for LDML-T6.

* `Z4 → Z2` gains the equation `x + x = 0`.
* A nonterminal three-to-two quotient gains idempotence.
* A left-zero quotient supplies a no-selected-gain control.
-/

namespace LessMore.Toys.QuotientIdentity

open LessMore.Algebra

inductive AddZeroOp where
  | zero
  | add
  deriving DecidableEq

def addZeroArity : AddZeroOp → Nat
  | .zero => 0
  | .add => 2

def addZeroSig : Signature where
  Op := AddZeroOp
  arity := addZeroArity

inductive Z4 where
  | z0 | z1 | z2 | z3
  deriving DecidableEq

inductive Z2 where
  | z0 | z1
  deriving DecidableEq

/-- Addition modulo four, written as an explicit finite table. -/
def add4 : Z4 → Z4 → Z4
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z3
  | .z1, .z3 => .z0
  | .z2, .z1 => .z3
  | .z2, .z2 => .z0
  | .z2, .z3 => .z1
  | .z3, .z1 => .z0
  | .z3, .z2 => .z1
  | .z3, .z3 => .z2

/-- Addition modulo two. -/
def add2 : Z2 → Z2 → Z2
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z0

/-- The source algebra `Z/4Z` in the tiny signature. -/
def z4Alg : Alg addZeroSig Z4 where
  interp
    | .zero, _ => .z0
    | .add, xs => add4 (xs (0 : Fin 2)) (xs (1 : Fin 2))

/-- The quotient algebra `Z/2Z`. -/
def z2Alg : Alg addZeroSig Z2 where
  interp
    | .zero, _ => .z0
    | .add, xs => add2 (xs (0 : Fin 2)) (xs (1 : Fin 2))

/-- Parity quotient. -/
def parity : Z4 → Z2
  | .z0 => .z0
  | .z1 => .z1
  | .z2 => .z0
  | .z3 => .z1

/-- Parity is a homomorphism. -/
def parityHom : AlgHom z4Alg z2Alg where
  toFun := parity
  map_op := by
    intro o xs
    cases o with
    | zero => rfl
    | add =>
        show parity (add4 (xs (0 : Fin 2)) (xs (1 : Fin 2))) =
          add2 (parity (xs (0 : Fin 2))) (parity (xs (1 : Fin 2)))
        cases h0 : xs (0 : Fin 2) <;> cases h1 : xs (1 : Fin 2) <;> rfl

/-- Parity is surjective. -/
theorem parity_surjective : Function.Surjective parity := by
  intro y
  cases y with
  | z0 => exact ⟨Z4.z0, rfl⟩
  | z1 => exact ⟨Z4.z1, rfl⟩

abbrev Var := Bool

def xTerm : Term addZeroSig Var := Term.var false

def doubleTerm : Term addZeroSig Var :=
  Term.app .add (fun _ => xTerm)

def zeroTerm : Term addZeroSig Var :=
  Term.app .zero (fun i => Fin.elim0 i)

def doubleZeroEquation : Equation addZeroSig Var where
  lhs := doubleTerm
  rhs := zeroTerm

/-- The quotient validates exponent two. -/
theorem z2_double_zero : doubleZeroEquation.Holds z2Alg := by
  intro ρ
  show add2 (ρ false) (ρ false) = Z2.z0
  cases h : ρ false <;> rfl

/-- The source does not validate exponent two. -/
theorem z4_not_double_zero : ¬ doubleZeroEquation.Holds z4Alg := by
  intro h
  have hbad := h (fun _ => Z4.z1)
  cases hbad

/-- LDML-T6 strict law gain in one conjunction. -/
theorem strict_quotient_law_gain :
    (¬ doubleZeroEquation.Holds z4Alg) ∧ doubleZeroEquation.Holds z2Alg := by
  exact ⟨z4_not_double_zero, z2_double_zero⟩

/-- The general theorem still certifies every law that already held upstairs. -/
theorem every_z4_equation_survives (e : Equation addZeroSig Var) :
    e.Holds z4Alg → e.Holds z2Alg := by
  exact equation_holds_of_surjective_hom parityHom parity_surjective e

/-! ## Minimal nonterminal three-to-two witness -/

inductive MulOp where
  | mul

def mulSig : Signature where
  Op := MulOp
  arity := fun _ => 2

inductive Three where
  | a | b | c
  deriving DecidableEq

/-- A three-element algebra.  The first row moves `a*a` from `a` to `b`, while
all outputs remain in the left input's quotient block. -/
def mulThree : Three → Three → Three
  | .a, _ => .b
  | .b, _ => .b
  | .c, _ => .c

/-- The two-element quotient is left-zero and therefore idempotent. -/
def mulTwo : Z2 → Z2 → Z2 := fun x _ => x

def threeAlg : Alg mulSig Three where
  interp := fun _ xs => mulThree (xs (0 : Fin 2)) (xs (1 : Fin 2))

def twoLeftZeroAlg : Alg mulSig Z2 where
  interp := fun _ xs => mulTwo (xs (0 : Fin 2)) (xs (1 : Fin 2))

def collapseThree : Three → Z2
  | .a => .z0
  | .b => .z0
  | .c => .z1

def collapseThreeHom : AlgHom threeAlg twoLeftZeroAlg where
  toFun := collapseThree
  map_op := by
    intro _ xs
    show collapseThree (mulThree (xs (0 : Fin 2)) (xs (1 : Fin 2))) =
      mulTwo (collapseThree (xs (0 : Fin 2))) (collapseThree (xs (1 : Fin 2)))
    cases h0 : xs (0 : Fin 2) <;> cases h1 : xs (1 : Fin 2) <;> rfl

theorem collapseThree_surjective : Function.Surjective collapseThree := by
  intro y
  cases y with
  | z0 => exact ⟨Three.a, rfl⟩
  | z1 => exact ⟨Three.c, rfl⟩

def idemEquation : Equation mulSig Var where
  lhs := Term.app .mul (fun _ => Term.var false)
  rhs := Term.var false

theorem quotient_idempotent : idemEquation.Holds twoLeftZeroAlg := by
  intro ρ
  rfl

theorem source_not_idempotent : ¬ idemEquation.Holds threeAlg := by
  intro h
  have hbad := h (fun _ => Three.a)
  cases hbad

theorem minimal_nonterminal_law_gain :
    (¬ idemEquation.Holds threeAlg) ∧ idemEquation.Holds twoLeftZeroAlg := by
  exact ⟨source_not_idempotent, quotient_idempotent⟩

/-! ## Full-theory null control for left-zero algebras -/

/-- The leftmost variable of a term in the one-binary-operation signature. -/
def leftmost {V : Type} : Term mulSig V → V
  | .var v => v
  | .app _ args => leftmost (args (0 : Fin 2))

/-- Left-zero algebra on an arbitrary carrier. -/
def leftZeroAlg (A : Type) : Alg mulSig A where
  interp := fun _ xs => xs (0 : Fin 2)

/-- Every term in a left-zero algebra evaluates to its leftmost variable. -/
theorem eval_leftZero {V A : Type} (ρ : V → A) (t : Term mulSig V) :
    Term.eval (leftZeroAlg A) ρ t = ρ (leftmost t) := by
  induction t with
  | var v => rfl
  | app o args ih =>
      cases o
      exact ih (0 : Fin 2)

/-- On any carrier with two distinct points, a left-zero equation holds exactly
when the two terms have the same leftmost variable. -/
theorem leftZero_holds_iff_leftmost_eq
    {V A : Type} [DecidableEq V] (a b : A) (hab : a ≠ b)
    (e : Equation mulSig V) :
    e.Holds (leftZeroAlg A) ↔ leftmost e.lhs = leftmost e.rhs := by
  constructor
  · intro hholds
    apply Classical.byContradiction
    intro hvars
    let ρ : V → A := fun v => if v = leftmost e.lhs then a else b
    have heq := hholds ρ
    rw [eval_leftZero, eval_leftZero] at heq
    have hleft : ρ (leftmost e.lhs) = a := by
      simp [ρ]
    have hright : ρ (leftmost e.rhs) = b := by
      have hrev : leftmost e.rhs ≠ leftmost e.lhs := fun h => hvars h.symm
      simp [ρ, hrev]
    rw [hleft, hright] at heq
    exact hab heq
  · intro hvars ρ
    rw [eval_leftZero, eval_leftZero, hvars]

/-- All nontrivial left-zero algebras have the same equational theory.  This is
the full-theory null control: the strict quotient from four points to two gains
no equation at all. -/
theorem left_zero_null_full_theory (e : Equation mulSig Var) :
    e.Holds (leftZeroAlg Z4) ↔ e.Holds (leftZeroAlg Z2) := by
  rw [leftZero_holds_iff_leftmost_eq Z4.z0 Z4.z1 (by intro h; cases h) e]
  rw [leftZero_holds_iff_leftmost_eq Z2.z0 Z2.z1 (by intro h; cases h) e]

end LessMore.Toys.QuotientIdentity
