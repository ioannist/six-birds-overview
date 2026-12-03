import GeneratorCurrency.Imports
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.NNRat.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace GeneratorCurrency

/-! Phase 1 definitions use exact rational arithmetic. -/

/-- D3-D1: an action of additive time on states. -/
structure TemporalAction (T X : Type*) [AddMonoid T] where
  run : T → X → X
  zero : run 0 = id
  add : ∀ s t, run (s + t) = run s ∘ run t

/-- D3-D1: a protocol may use a different transition at each round. -/
structure StageProtocol (X : Type*) where
  step : ℕ → X → X

/-- D3-D1: cumulative maps are composed in chronological order. -/
def StageProtocol.cumulative {X : Type*} (P : StageProtocol X) : ℕ → X → X
  | 0 => id
  | t + 1 => P.step t ∘ P.cumulative t

/-- D3-D2: finitely many finite-arity relations on a finite carrier. -/
structure FiniteRelational (X : Type*) [Fintype X] [DecidableEq X] where
  Index : Type*
  [finiteIndex : Fintype Index]
  arity : Index → ℕ
  rel : (i : Index) → (Fin (arity i) → X) → Prop

attribute [instance] FiniteRelational.finiteIndex

/-- D3-D2: preservation of every declared relation. -/
def FiniteRelational.Preserves {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteRelational X) (g : X → X) : Prop :=
  ∀ i xs, P.rel i xs → P.rel i (g ∘ xs)

/-- D3-D2: an audited symmetry has forward and inverse preservation receipts. -/
structure AuditedSymmetry {X : Type*} [Fintype X] [DecidableEq X]
    (P : FiniteRelational X) where
  equiv : _root_.Equiv X X
  forward : P.Preserves equiv
  inverse : P.Preserves equiv.symm

/-- D3-D2: an arbitrary validity set of bijections carries no closure law. -/
abbrev ValiditySet (X : Type*) := Set (_root_.Equiv X X)

/-- D3-D3: a rational-valued charge. -/
abbrev Charge (X : Type*) := X → ℚ

/-- D3-D3: a charge conserved by every time step. -/
def Conserved {T X : Type*} [AddMonoid T] (τ : TemporalAction T X)
    (Q : Charge X) : Prop := ∀ t x, Q (τ.run t x) = Q x

/-- D3-D3: the formal gradient of a multivariate polynomial. -/
noncomputable def formalGradient {n : Type*} [Fintype n] [DecidableEq n]
    (Q : MvPolynomial n ℚ) (x : n → ℚ) : n → ℚ :=
  fun i => MvPolynomial.eval x (MvPolynomial.pderiv i Q)

/-- D3-D3: the algebraic derivative pairs the formal gradient with `A x`. -/
noncomputable def directionalDerivative {n : Type*} [Fintype n] [DecidableEq n]
    (Q : MvPolynomial n ℚ) (x v : n → ℚ) : ℚ :=
  dotProduct (formalGradient Q x) v

/-- D3-D3: the algebraic derivative along a linear generator. -/
noncomputable def algebraicDerivative {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (Q : MvPolynomial n ℚ) (x : n → ℚ) : ℚ :=
  directionalDerivative Q x (A.mulVec x)

/-- D3-D4: skewness is the transpose equation required by the contract. -/
def IsSkew {n : Type*} (J : Matrix n n ℚ) : Prop := J.transpose = -J

/-- D3-D4: symmetric storage and a skew coupling matrix. -/
structure HamiltonianData (n : Type*) [Fintype n] [DecidableEq n] where
  S : Matrix n n ℚ
  J : Matrix n n ℚ
  symmetric : S.transpose = S
  skew : IsSkew J

/-- D3-D4: the Hamiltonian generator `J S`. -/
def HamiltonianData.generator {n : Type*} [Fintype n] [DecidableEq n]
    (D : HamiltonianData n) : Matrix n n ℚ := D.J * D.S

/-- D3-D4: quadratic storage `xᵀ S x / 2`. -/
def quadraticStorage {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) (x : n → ℚ) : ℚ :=
  (dotProduct x (S.mulVec x)) / 2

/-- D3-D4: nondegeneracy is a nonzero determinant. -/
def Nondegenerate {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℚ) : Prop := S.det ≠ 0

/-- D3-D5: the matrix that must be invertible for the Cayley step. -/
def cayleyDenominator {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) : Matrix n n ℚ := 1 - (1 / 2 : ℚ) • A

/-- D3-D5: the Cayley step, with its nonsingularity receipt. -/
structure CayleyStep (n : Type*) [Fintype n] [DecidableEq n] where
  A : Matrix n n ℚ
  invertible : (cayleyDenominator A).det ≠ 0

noncomputable def CayleyStep.matrix {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) : Matrix n n ℚ :=
  (cayleyDenominator C.A)⁻¹ * (1 + (1 / 2 : ℚ) • C.A)

/-- D3-D5: matrix powers give the induced natural-time action. -/
noncomputable def CayleyStep.actionNat {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n) : TemporalAction ℕ (n → ℚ) where
  run t x := (C.matrix ^ t).mulVec x
  zero := by funext x; simp
  add := by
    intro s t
    funext x
    simp [pow_add, Matrix.mulVec_mulVec, Function.comp_def]

/-- D3-D5: if the second Cayley factor is also nonsingular, integer matrix
powers give a reversible temporal action. -/
noncomputable def CayleyStep.actionInt {n : Type*} [Fintype n] [DecidableEq n]
    (C : CayleyStep n)
    (hplus : (1 + (1 / 2 : ℚ) • C.A).det ≠ 0) :
    TemporalAction ℤ (n → ℚ) where
  run t x := (C.matrix ^ t).mulVec x
  zero := by funext x; simp
  add := by
    have hm : IsUnit (cayleyDenominator C.A).det := isUnit_iff_ne_zero.mpr C.invertible
    have hn : IsUnit (1 + (1 / 2 : ℚ) • C.A).det := isUnit_iff_ne_zero.mpr hplus
    have hp : IsUnit C.matrix.det := by
      rw [CayleyStep.matrix, Matrix.det_mul]
      exact ((cayleyDenominator C.A).isUnit_nonsing_inv_det hm).mul hn
    intro s t
    funext x
    simp [Matrix.zpow_add hp, Matrix.mulVec_mulVec, Function.comp_def]

/-- D3-D6: a rational open system with matching state and input dimensions. -/
structure OpenSystem (n m : Type*) [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] extends HamiltonianData n where
  B : Matrix n m ℚ

/-- D3-D6: an implicit midpoint step with its exact equation. -/
structure MidpointStep {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (D : OpenSystem n m) where
  before : n → ℚ
  after : n → ℚ
  input : m → ℚ
  equation : after = before + (D.generator).mulVec ((before + after) / 2) + D.B.mulVec input

/-- D3-D6: the midpoint state, output, and supply. -/
def MidpointStep.midpoint {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : OpenSystem n m}
    (s : MidpointStep D) : n → ℚ := (s.before + s.after) / 2

def MidpointStep.output {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : OpenSystem n m}
    (s : MidpointStep D) : m → ℚ := D.B.transpose.mulVec (D.S.mulVec s.midpoint)

def MidpointStep.supply {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : OpenSystem n m}
    (s : MidpointStep D) : ℚ := dotProduct s.output s.input

/-- D3-D6: a run stores the supplies from a sequence of midpoint steps. -/
def ledgerBalance {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {D : OpenSystem n m}
    (steps : List (MidpointStep D)) : ℚ := (steps.map MidpointStep.supply).sum

/-- D3-D7: a declared linear interconnection on stacked outputs. -/
structure Interconnection (m : Type*) [Fintype m] [DecidableEq m] where
  K : Matrix m m ℚ
  currencyUnit : ℚ
  currencyUnit_ne_zero : currencyUnit ≠ 0

/-- D3-D7: feedback inputs are `u = K y`. -/
def Interconnection.input {m : Type*} [Fintype m] [DecidableEq m]
    (C : Interconnection m) (y : m → ℚ) : m → ℚ := C.K.mulVec y

/-- D3-D7: internal supply `yᵀ K y`. -/
def Interconnection.internalSupply {m : Type*} [Fintype m] [DecidableEq m]
    (C : Interconnection m) (y : m → ℚ) : ℚ := dotProduct y (C.input y)

/-- D3-D8: symmetric quadratic forms conserved by a generator form a submodule. -/
def conservedForms {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) : Submodule ℚ (Matrix n n ℚ) where
  carrier := {S | S.transpose = S ∧ A.transpose * S + S * A = 0}
  zero_mem' := by simp
  add_mem' := by
    intro S T hS hT
    constructor
    · simp [Matrix.transpose_add, hS.1, hT.1]
    · calc
        A.transpose * (S + T) + (S + T) * A =
            (A.transpose * S + S * A) + (A.transpose * T + T * A) := by
              simp only [mul_add, add_mul]; abel
        _ = 0 := by rw [hS.2, hT.2]; simp
  smul_mem' := by
    intro c S hS
    constructor
    · simp [Matrix.transpose_smul, hS.1]
    · calc
        A.transpose * (c • S) + (c • S) * A =
            c • (A.transpose * S + S * A) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
        _ = 0 := by rw [hS.2]; simp

/-- D3-D9: baseline, nonzero scale, and a chosen conserved form. -/
structure NormalizationReceipt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) where
  baseline : ℚ
  scale : ℚ
  scale_ne_zero : scale ≠ 0
  chosen : conservedForms A
  chosen_ne_zero : chosen ≠ 0

/-- D3-D9: the receipt turns its three fields into a calibrated storage. -/
def NormalizationReceipt.storage {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℚ} (R : NormalizationReceipt A) (x : n → ℚ) : ℚ :=
  R.baseline + R.scale * quadraticStorage R.chosen.val x

/-- D3-D10: finite directed edges with rational system-side transfers. -/
structure TransitionLedger (X : Type*) [Fintype X] [DecidableEq X] where
  Edge : Type*
  [finiteEdge : Fintype Edge]
  [decidableEdge : DecidableEq Edge]
  source : Edge → X
  target : Edge → X
  transfer : Edge → ℚ

attribute [instance] TransitionLedger.finiteEdge
attribute [instance] TransitionLedger.decidableEdge

/-- D3-D10: a state potential witnesses exact transfer. -/
def TransitionLedger.IsPotential {X : Type*} [Fintype X] [DecidableEq X]
    (L : TransitionLedger X) (φ : X → ℚ) : Prop :=
  ∀ e, φ (L.target e) - φ (L.source e) = L.transfer e

/-- D3-D10: exactness means some potential exists. -/
def TransitionLedger.Exact {X : Type*} [Fintype X] [DecidableEq X]
    (L : TransitionLedger X) : Prop := ∃ φ, L.IsPotential φ

/-- D3-D10/CD-12: an enabled partial port changes the charge by `a`. -/
structure TransferPort {X : Type*} (Q : Charge X) where
  apply : X → ℚ → Option X
  charge_change : ∀ x a x', apply x a = some x' → Q x' = Q x + a

/-- D3-D10/CD-12: a finite declared list of ports. -/
structure PortPackage {X : Type*} (Q : Charge X) where
  ports : List (TransferPort Q)

/-- D3-D10/CD-12: a licensed transaction is an enabled nonzero transfer
through a declared port. -/
def PortPackage.Licensed {X : Type*} {Q : Charge X} (P : PortPackage Q)
    (x : X) (a : ℚ) (y : X) : Prop :=
  a ≠ 0 ∧ ∃ p ∈ P.ports, p.apply x a = some y

/-- D3-D10/CD-12: transferability requires an actual licensed transaction. -/
def PortPackage.Transferable {X : Type*} {Q : Charge X}
    (P : PortPackage Q) : Prop := ∃ x a y, P.Licensed x a y

/-- D3-D11: required repairs, a positive gap, a positive gain bound, and costs. -/
structure RepairClass (R : Type*) where
  cost : R → ℚ≥0
  gain : R → ℚ
  Req : R → Prop
  delta : ℚ
  delta_pos : 0 < delta
  K : ℚ
  K_pos : 0 < K
  required_gap : ∀ r, Req r → delta ≤ gain r
  gain_bound : ∀ r, gain r ≤ K * (cost r : ℚ)

/-- D3-D11: costs of a finite repair sequence add. -/
def RepairClass.totalCost {R : Type*} (P : RepairClass R)
    (rs : List R) : ℚ≥0 := (rs.map P.cost).sum

end GeneratorCurrency
