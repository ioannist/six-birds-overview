import AccessRank.Imports
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace AccessRank

open LinearMap

/-! The finite-dimensional rational carrier and its admitted linear readouts. -/

/-- D2-D1: a finite family of admitted linear probes on a rational state space. -/
structure LinearAccess (V : Type*) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] where
  Probe : Type*
  [finiteProbe : Fintype Probe]
  probes : Probe → Module.Dual ℚ V

attribute [instance] LinearAccess.finiteProbe

/-- D2-D1: simultaneous evaluation of the admitted probes. -/
def LinearAccess.readout {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : LinearAccess V) : V →ₗ[ℚ] (A.Probe → ℚ) where
  toFun v i := A.probes i v
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

/-- D2-D2: access is the span of the admitted probes in the dual space. -/
def LinearAccess.accessSpace {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : LinearAccess V) : Submodule ℚ (Module.Dual ℚ V) :=
  Submodule.span ℚ (Set.range A.probes)

/-- D2-D2: access rank is the dimension of the probe span. -/
noncomputable def LinearAccess.accessRank {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : LinearAccess V) : ℕ :=
  Module.finrank ℚ A.accessSpace

/-- D2-D2: the probe span and the simultaneous readout image have the same
finite dimension. This is the row-space/readout-rank adapter. -/
theorem LinearAccess.accessRank_eq_readout_range {V : Type*} [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (A : LinearAccess V) :
    A.accessRank = Module.finrank ℚ A.readout.range := by
  have hker : A.accessSpace.dualCoannihilator = A.readout.ker := by
    ext v
    change v ∈ (A.accessSpace.dualCoannihilator : Set V) ↔ A.readout v = 0
    rw [LinearAccess.accessSpace, Submodule.coe_dualCoannihilator_span]
    constructor
    · intro hv
      funext i
      exact hv (A.probes i) ⟨i, rfl⟩
    · intro hv f hf
      obtain ⟨i, rfl⟩ := hf
      have h := congrArg (fun y : A.Probe → ℚ => y i) hv
      exact h
  have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq A.accessSpace
  have hr := LinearMap.finrank_range_add_finrank_ker A.readout
  rw [hker] at ha
  change A.accessRank + Module.finrank ℚ A.readout.ker = Module.finrank ℚ V at ha
  omega

/-- D2-D2: the state quotient by observationally invisible directions. -/
abbrev LinearAccess.accessQuotient {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : LinearAccess V) : Type _ :=
  V ⧸ A.readout.ker

/-- D2-D2: the reached linear image of the readout. -/
abbrev LinearAccess.reachedImage {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : LinearAccess V) : Type _ :=
  A.readout.range

/-- D2-D3: invertible state coordinates change a probe by precomposition with
the inverse coordinate map. -/
def coordinateProbe {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V ≃ₗ[ℚ] V) (ℓ : Module.Dual ℚ V) : Module.Dual ℚ V :=
  ℓ.comp T.symm.toLinearMap

/-- D2-D3: a probe-basis change is exactly equality of the admitted spans. -/
def SameProbeSpan {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A B : LinearAccess V) : Prop :=
  A.accessSpace = B.accessSpace

/-- D2-D3: a package change is supplied data for the replacement family; no
rank or receipt equality is built into this type. -/
structure PackageChange (V : Type*) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] where
  before : LinearAccess V
  after : LinearAccess V

/-- D2-D3: source and price are independent of the access-rank definition. -/
structure SourcePriceReceipt where
  source : String
  price : ℚ

/-- D2-D9: an increasing sequence of finite admitted probe families. -/
structure ProbeGeneration (V : Type*) [AddCommGroup V] [Module ℚ V] where
  family : ℕ → Finset (Module.Dual ℚ V)
  monotone : ∀ k, family k ⊆ family (k + 1)

/-- D2-D9: a span-determined rule applies one fixed subspace operator. -/
structure SpanDeterminedRule (V : Type*) [AddCommGroup V] [Module ℚ V] where
  generation : ProbeGeneration V
  step : Submodule ℚ (Module.Dual ℚ V) → Submodule ℚ (Module.Dual ℚ V)
  evolves : ∀ k,
    Submodule.span ℚ (generation.family (k + 1) : Set (Module.Dual ℚ V)) =
      step (Submodule.span ℚ (generation.family k : Set (Module.Dual ℚ V)))

/-- D2-D9: a Krylov rule adjoins every probe precomposed with every fixed
state endomorphism at the next stage. -/
structure KrylovRule (V : Type*) [AddCommGroup V] [Module ℚ V]
    [DecidableEq (Module.Dual ℚ V)] [DecidableEq (V →ₗ[ℚ] V)] where
  generation : ProbeGeneration V
  operators : Finset (V →ₗ[ℚ] V)
  evolves : ∀ k,
    generation.family (k + 1) = generation.family k ∪
      (generation.family k).biUnion (fun ℓ =>
        operators.image (fun A => ℓ.comp A))

/-- D2-D10: the maximum absolute entry of a finite rational matrix, with
zero for an empty index product. -/
noncomputable def maxEntryNorm {m n : Type*} [Fintype m] [Fintype n]
    (E : Matrix m n ℚ) : ℚ :=
  (Finset.univ.toList.map (fun p : m × n => |E p.1 p.2|)).foldl max 0

/-- D2-D10: matrices preserving the declared column relations `N`. -/
def DependenceClass {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (N : Matrix n r ℚ) : Set (Matrix m n ℚ) :=
  {A | A * N = 0}

/-- D2-D10: a selected square minor with positive determinant margin and a
declared upper bound on the absolute values of its entries. -/
structure MinorMargin {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) where
  order : ℕ
  rows : Fin order → m
  cols : Fin order → n
  margin : ℚ
  positive : 0 < margin
  entryBound : ℚ
  determinant : |(A.submatrix rows cols).det| = margin
  bounded : ∀ i j, |A (rows i) (cols j)| ≤ entryBound

end AccessRank
