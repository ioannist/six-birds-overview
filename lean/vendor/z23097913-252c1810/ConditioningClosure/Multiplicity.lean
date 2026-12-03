import ConditioningClosure.Parametric
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace ConditioningClosure

open LadderCompose
open scoped BigOperators

universe u v

variable {α : Type u} [Fintype α]

/-- Signed fixed subspace of a stochastic kernel: rows that are fixed under
right multiplication by the kernel. This is the left eigenspace of eigenvalue 1
in signed row space. -/
def signedFixedSubspace (E : StochasticKernel α α) : Submodule Rat (Row α) where
  carrier := {r | rowMul r E.val = r}
  zero_mem' := by
    funext y
    simp [rowMul]
  add_mem' := by
    intro r s hr hs
    funext y
    change rowMul (r + s) E.val y = r y + s y
    calc
      _ = rowMul r E.val y + rowMul s E.val y := by
        simp [rowMul, add_mul, Finset.sum_add_distrib]
      _ = _ := by rw [hr, hs]
  smul_mem' := by
    intro c r hr
    funext y
    change rowMul (c • r) E.val y = c * r y
    calc
      _ = c * rowMul r E.val y := by
        simp [rowMul, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [hr]

/-- Stationary probability rows: nonnegative coordinates, mass one, and
exactly fixed under the kernel. No numerical label substitutes for this set. -/
def stationaryRows (E : StochasticKernel α α) : Set (Row α) :=
  {r | (∀ x, 0 ≤ r x) ∧ rowMass r = 1 ∧ rowMul r E.val = r}

noncomputable def stationaryAffineDimension (E : StochasticKernel α α) : Nat :=
  Module.finrank Rat (affineSpan Rat (stationaryRows E)).direction

noncomputable def signedFixedDimension (E : StochasticKernel α α) : Nat :=
  Module.finrank Rat (signedFixedSubspace E)

/-- Positive-support edge of a finite stochastic kernel. -/
def PositiveSupportEdge (E : StochasticKernel α α) (x y : α) : Prop :=
  0 < E.val x y

/-- Reachability in the positive-support graph. -/
def SupportReachable (E : StochasticKernel α α) (x y : α) : Prop :=
  Relation.ReflTransGen (PositiveSupportEdge E) x y

/-- Communication in the positive-support graph. -/
def Communicates (E : StochasticKernel α α) (x y : α) : Prop :=
  SupportReachable E x y ∧ SupportReachable E y x

/-- A set has no positive transition leaving it. -/
def IsClosedSet (E : StochasticKernel α α) (C : α → Prop) : Prop :=
  ∀ ⦃x y⦄, C x → PositiveSupportEdge E x y → C y

/-- Closed support sets contain every state reachable from one of their states. -/
theorem closedSet_reachable
    (E : StochasticKernel α α) (C : α → Prop)
    (hclosed : IsClosedSet E C) {x y : α}
    (hx : C x) (hxy : SupportReachable E x y) : C y := by
  induction hxy with
  | refl => exact hx
  | tail hab hbc ih => exact hclosed ih hbc

/-- Finite graph-theoretic closed communicating class. -/
def IsClosedCommunicatingClass
    (E : StochasticKernel α α) (C : α → Prop) : Prop :=
  (∃ x, C x) ∧
  (∀ ⦃x y⦄, C x → C y → Communicates E x y) ∧
  IsClosedSet E C

/-- Two closed communicating classes that meet must have the same carrier. -/
theorem closedCommunicatingClass_eq_of_intersects
    (E : StochasticKernel α α) (C D : α → Prop)
    (hC : IsClosedCommunicatingClass E C)
    (hD : IsClosedCommunicatingClass E D)
    (z : α) (hzC : C z) (hzD : D z) : C = D := by
  funext x
  apply propext
  constructor
  · intro hx
    exact closedSet_reachable E D hD.2.2 hzD (hC.2.1 hx hzC).2
  · intro hx
    exact closedSet_reachable E C hC.2.2 hzC (hD.2.1 hx hzD).2

/-- Distinct members of an injectively indexed closed-class family are disjoint. -/
theorem closedClassFamily_disjoint
    {ι : Type v} (E : StochasticKernel α α) (C : ι → α → Prop)
    (hclosed : ∀ i, IsClosedCommunicatingClass E (C i))
    (hinj : Function.Injective C) :
    ∀ i j, i ≠ j → ∀ x, ¬ (C i x ∧ C j x) := by
  intro i j hij x hboth
  exact hij (hinj (closedCommunicatingClass_eq_of_intersects
    E (C i) (C j) (hclosed i) (hclosed j) x hboth.1 hboth.2))

/-- Two kernels have exactly the same positive-support graph. -/
def SamePositiveSupport (E F : StochasticKernel α α) : Prop :=
  ∀ x y, PositiveSupportEdge E x y ↔ PositiveSupportEdge F x y

/-- Equality of positive-support graphs is decidable on a finite carrier. -/
instance samePositiveSupportDecidable [DecidableEq α]
    (E F : StochasticKernel α α) : Decidable (SamePositiveSupport E F) := by
  unfold SamePositiveSupport PositiveSupportEdge
  infer_instance

/-- Exact support equality transports finite path reachability. -/
theorem supportReachable_iff_of_samePositiveSupport
    (E F : StochasticKernel α α) (h : SamePositiveSupport E F)
    (x y : α) : SupportReachable E x y ↔ SupportReachable F x y := by
  constructor
  · intro hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
        exact Relation.ReflTransGen.tail ih ((h _ _).1 hbc)
  · intro hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
        exact Relation.ReflTransGen.tail ih ((h _ _).2 hbc)

/-- Support-graph-preserving perturbations preserve the closed communicating
class predicates exactly. -/
theorem closedCommunicatingClass_iff_of_samePositiveSupport
    (E F : StochasticKernel α α) (h : SamePositiveSupport E F)
    (C : α → Prop) :
    IsClosedCommunicatingClass E C ↔ IsClosedCommunicatingClass F C := by
  constructor
  · rintro ⟨hne, hcomm, hclosed⟩
    refine ⟨hne, ?_, ?_⟩
    · intro x y hx hy
      have hxy := hcomm hx hy
      exact ⟨(supportReachable_iff_of_samePositiveSupport E F h x y).1 hxy.1,
        (supportReachable_iff_of_samePositiveSupport E F h y x).1 hxy.2⟩
    · intro x y hx hxy
      exact hclosed hx ((h x y).2 hxy)
  · rintro ⟨hne, hcomm, hclosed⟩
    refine ⟨hne, ?_, ?_⟩
    · intro x y hx hy
      have hxy := hcomm hx hy
      exact ⟨(supportReachable_iff_of_samePositiveSupport E F h x y).2 hxy.1,
        (supportReachable_iff_of_samePositiveSupport E F h y x).2 hxy.2⟩
    · intro x y hx hxy
      exact hclosed hx ((h x y).1 hxy)

/-- Convex mixture of a finite family of stationary rows. -/
def stationaryMixture
    {ι : Type v} [Fintype ι]
    (weights : ProbabilityRow ι) (extreme : ι → ProbabilityRow α) : Row α :=
  fun a => ∑ i, weights.val i * (extreme i).val a

/-- A proof-carrying finite stationary-simplex decomposition. The general
closed-recurrent-class construction is proved in the mathematical dossier; the
Mathlib-free Lean core consumes this certificate rather than importing a large
Perron--Frobenius development. -/
structure StationarySimplexCertificate
    (E : StochasticKernel α α) (ι : Type v) [Fintype ι] where
  classCarrier : ι → α → Prop
  classClosedRecurrent : ∀ i, IsClosedCommunicatingClass E (classCarrier i)
  classDisjoint : ∀ i j, i ≠ j → ∀ x, ¬ (classCarrier i x ∧ classCarrier j x)
  extreme : ι → ProbabilityRow α
  extremeFixed : ∀ i, ExactFixed E (extreme i)
  extremeSupport : ∀ i x, 0 < (extreme i).val x ↔ classCarrier i x
  pairwiseSeparated : ∀ i j, i ≠ j → 0 < rowDistance (extreme i).val (extreme j).val
  everyFixedDecomposes : ∀ μ : ProbabilityRow α,
    ExactFixed E μ → ∃ weights : ProbabilityRow ι,
      μ.val = stationaryMixture weights extreme
  decompositionUnique : ∀ μ : ProbabilityRow α,
    ExactFixed E μ → ∀ w₁ w₂ : ProbabilityRow ι,
      μ.val = stationaryMixture w₁ extreme →
      μ.val = stationaryMixture w₂ extreme → w₁.val = w₂.val
  closedClassReceipt : ι → String

/-- Exact multiplicity is represented by two separated exact fixed rows. -/
structure ExactMultiplicityWitness (E : StochasticKernel α α) where
  left : ProbabilityRow α
  right : ProbabilityRow α
  leftFixed : ExactFixed E left
  rightFixed : ExactFixed E right
  separated : 0 < rowDistance left.val right.val

/-- Mass assigned by a row to one declared recurrent class. -/
def stationaryClassMass
    (μ : ProbabilityRow α) (C : α → Prop) [DecidablePred C] : Rat :=
  ∑ x, if C x then μ.val x else 0

/-- Extremality inside the convex set of stationary probability rows. -/
def IsExtremeStationary
    (E : StochasticKernel α α) (π : ProbabilityRow α) : Prop :=
  ExactFixed E π ∧
  ∀ (μ ν : ProbabilityRow α) (t : Rat),
    ExactFixed E μ → ExactFixed E ν → 0 < t → t < 1 →
    π.val = (fun x => t * μ.val x + (1 - t) * ν.val x) →
    μ = π ∧ ν = π

/-- Full finite stationary-simplex geometry. The construction of this
certificate is the sole explicit finite-Markov input boundary: consumers do
not mistake projection from it for a Lean construction of recurrent classes.
The extreme-set equivalence, extreme count, and fixed/affine dimension fields
are actual geometric objects, not ad-hoc Nat labels. -/
structure StationarySimplexGeometryCertificate
    (E : StochasticKernel α α) (ι : Type v)
    [Fintype ι] [DecidableEq ι] where
  simplex : StationarySimplexCertificate E ι
  classDecidable : ∀ i, DecidablePred (simplex.classCarrier i)
  weightsAreClassMasses : ∀ μ : ProbabilityRow α,
    ExactFixed E μ → ∀ weights : ProbabilityRow ι,
    μ.val = stationaryMixture weights simplex.extreme → ∀ i,
      weights.val i = @stationaryClassMass α _ μ
        (simplex.classCarrier i) (classDecidable i)
  extremeIffClassLaw : ∀ π : ProbabilityRow α,
    IsExtremeStationary E π ↔ ∃ i, π = simplex.extreme i
  -- These are the two substantive dimension conclusions of the finite
  -- stationary-simplex theorem, stated on the actual spaces.
  signedFixedDimension_eq_card :
    Module.finrank Rat (signedFixedSubspace E) = Fintype.card ι
  stationaryAffineDimension_eq_card :
    Module.finrank Rat (affineSpan Rat (stationaryRows E)).direction =
      Fintype.card ι - 1
  multiplicityIffMultipleClasses :
    Nonempty (ExactMultiplicityWitness E) ↔ 2 ≤ Fintype.card ι

namespace StationarySimplexGeometryCertificate

/-- The class laws enumerate all extreme stationary rows. Injectivity is
derived from their positive pairwise separation; no equivalence is supplied. -/
noncomputable def extremeEquiv
    {E : StochasticKernel α α} {ι : Type v}
    [Fintype ι] [DecidableEq ι]
    (G : StationarySimplexGeometryCertificate E ι) :
    _root_.Equiv ι {π : ProbabilityRow α // IsExtremeStationary E π} :=
  _root_.Equiv.ofBijective
    (fun i => ⟨G.simplex.extreme i,
      (G.extremeIffClassLaw _).mpr ⟨i, rfl⟩⟩)
    (by
      constructor
      · intro i j h
        have heq : G.simplex.extreme i = G.simplex.extreme j :=
          congrArg Subtype.val h
        by_contra hne
        have hsep := G.simplex.pairwiseSeparated i j hne
        simp [heq] at hsep
      · intro π
        obtain ⟨i, hi⟩ := (G.extremeIffClassLaw π.val).mp π.property
        exact ⟨i, Subtype.ext hi.symm⟩)

/-- The actual extreme-row subtype has one element per recurrent class. -/
theorem extreme_count
    {E : StochasticKernel α α} {ι : Type v}
    [Fintype ι] [DecidableEq ι]
    (G : StationarySimplexGeometryCertificate E ι) :
    Nat.card {π : ProbabilityRow α // IsExtremeStationary E π} =
      Fintype.card ι := by
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr G.extremeEquiv.symm

end StationarySimplexGeometryCertificate

/-- A strict contraction cannot carry two separated exact fixed rows. -/
theorem no_exactMultiplicity_of_contractive
    (E : StochasticKernel α α) (C : ContractiveCompletion E)
    (M : ExactMultiplicityWitness E) : False := by
  have hzero := exactFixed_zero_distance_of_contractive
    E C M.left M.right M.leftFixed M.rightFixed
  have hsep := M.separated
  rw [hzero] at hsep
  exact (lt_irrefl 0) hsep

/-- If a pairwise contraction coefficient is at most one and two separated
exact fixed rows exist, the coefficient must equal one. This is the formal
core of `exact multiplicity implies lambda(E)=1`. -/
theorem exactMultiplicity_forces_coefficient_one
    (E : StochasticKernel α α) (M : ExactMultiplicityWitness E)
    (c : Rat) (hcOne : c ≤ 1)
    (hcontract : ProbabilityContractionBound E c) : c = 1 := by
  have h := hcontract M.left M.right
  have hleft := M.leftFixed
  have hright := M.rightFixed
  unfold ExactFixed at hleft hright
  rw [hleft, hright] at h
  have hscaled : 1 * rowDistance M.left.val M.right.val ≤
      c * rowDistance M.left.val M.right.val := by
    simpa using h
  have hscaled' : rowDistance M.left.val M.right.val * 1 ≤
      rowDistance M.left.val M.right.val * c := by
    simpa [mul_comm] using hscaled
  have hone : 1 ≤ c := by
    have hd : 0 < rowDistance M.left.val M.right.val := M.separated
    nlinarith [hscaled', hd]
  exact le_antisymm hcOne hone


/-- Stable public name for the exact multiplicity obstruction. -/
theorem CC_T5_exact_multiplicity_implies_coefficient_one
    (E : StochasticKernel α α) (M : ExactMultiplicityWitness E)
    (c : Rat) (hcOne : c ≤ 1)
    (hcontract : ProbabilityContractionBound E c) : c = 1 :=
  exactMultiplicity_forces_coefficient_one E M c hcOne hcontract

/-- Stable public name for support-graph-preserving class persistence. -/
theorem CC_T6_support_graph_preserving_persistence
    (E F : StochasticKernel α α) (h : SamePositiveSupport E F)
    (C : α → Prop) :
    IsClosedCommunicatingClass E C ↔ IsClosedCommunicatingClass F C :=
  closedCommunicatingClass_iff_of_samePositiveSupport E F h C

/-- A finite separated family of approximate fixed points. `Nodup` prevents
list multiplicity from being mistaken for object multiplicity. -/
structure SeparatedApproxFamily
    (E : StochasticKernel α α) (η s : Rat) where
  members : List (ProbabilityRow α)
  separationPositive : 0 < s
  nodup : members.Nodup
  approximate : ∀ μ, μ ∈ members → ApproxFixed E μ η
  separated : ∀ μ, μ ∈ members → ∀ ν, ν ∈ members →
    μ ≠ ν → s ≤ rowDistance μ.val ν.val

/-- Existence form of separated approximate multiplicity. -/
def HasSeparatedApproxMultiplicity
    (E : StochasticKernel α α) (η s : Rat) (k : Nat) : Prop :=
  ∃ family : SeparatedApproxFamily E η s, family.members.length = k

namespace SeparatedApproxFamily

/-- CC-T6C at proof-object level: the same separated family survives a kernel
perturbation after increasing residual tolerance by the perturbation radius. -/
def transport
    (P : KernelPerturbation (α := α)) {η s : Rat}
    (family : SeparatedApproxFamily P.before η s) :
    SeparatedApproxFamily P.after (η + P.radius) s where
  members := family.members
  separationPositive := family.separationPositive
  nodup := family.nodup
  approximate := by
    intro μ hμ
    exact P.filtrationInterleaving.forward μ η (family.approximate μ hμ)
  separated := family.separated

end SeparatedApproxFamily

/-- Separated approximate multiplicity is transported by CC-T3. -/
theorem separatedApproxMultiplicity_transport
    (P : KernelPerturbation (α := α)) {η s : Rat} {k : Nat}
    (h : HasSeparatedApproxMultiplicity P.before η s k) :
    HasSeparatedApproxMultiplicity P.after (η + P.radius) s k := by
  rcases h with ⟨family, hlen⟩
  exact ⟨family.transport P, hlen⟩

/-- A uniform finite bound on all separated approximate families. This is the
precise total-boundedness input needed to construct a maximum cardinality. -/
structure SeparatedApproxPackingBound
    (E : StochasticKernel α α) (η s : Rat) where
  bound : Nat
  bounds : ∀ family : SeparatedApproxFamily E η s,
    family.members.length ≤ bound

/-- The actual maximum-cardinality packing, with an attaining family and a
universal maximality proof. -/
structure ApproxPackingNumberCertificate
    (E : StochasticKernel α α) (η s : Rat) where
  value : Nat
  realizes : HasSeparatedApproxMultiplicity E η s value
  maximal : ∀ family : SeparatedApproxFamily E η s,
    family.members.length ≤ value

def emptySeparatedApproxFamily
    (E : StochasticKernel α α) (η s : Rat) (hs : 0 < s) :
    SeparatedApproxFamily E η s where
  members := []
  separationPositive := hs
  nodup := by simp
  approximate := by simp
  separated := by simp

/-- A uniform packing bound constructs an attained maximum over achievable
natural cardinalities; the maximum itself is not supplied by the caller. -/
noncomputable def constructApproxPackingNumber
    (E : StochasticKernel α α) (η s : Rat) (hs : 0 < s)
    (B : SeparatedApproxPackingBound E η s) :
    ApproxPackingNumberCertificate E η s := by
  classical
  let values : Finset Nat :=
    (Finset.range (B.bound + 1)).filter
      (fun k => HasSeparatedApproxMultiplicity E η s k)
  have hzero : 0 ∈ values := by
    simp only [values, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _,
      ⟨emptySeparatedApproxFamily E η s hs, rfl⟩⟩
  have hv : values.Nonempty := ⟨0, hzero⟩
  let k := values.max' hv
  have hk : k ∈ values := Finset.max'_mem values hv
  have hrealizes : HasSeparatedApproxMultiplicity E η s k :=
    (Finset.mem_filter.mp hk).2
  exact {
    value := k
    realizes := hrealizes
    maximal := by
      intro family
      have hle := B.bounds family
      have hmem : family.members.length ∈ values := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), ⟨family, rfl⟩⟩
      exact Finset.le_max' values family.members.length hmem
  }

/-- Transport of an attaining source packing proves the advertised inequality
between actual maximum packing cardinalities. -/
theorem approxPackingNumber_transport
    (P : KernelPerturbation (α := α)) {η s : Rat}
    (source : ApproxPackingNumberCertificate P.before η s)
    (target : ApproxPackingNumberCertificate P.after (η + P.radius) s) :
    source.value ≤ target.value := by
  obtain ⟨family, hlen⟩ := source.realizes
  have hmax := target.maximal (family.transport P)
  simpa [SeparatedApproxFamily.transport, hlen] using hmax

/-- Public CC-T6 maximum-packing inequalities in both orientations. The
certificates can themselves be constructed from explicit uniform packing
bounds by `constructApproxPackingNumber`. -/
theorem CC_T6_approximate_packing_number_two_orientations
    (P : KernelPerturbation (α := α)) {η s : Rat}
    (beforeAtEta : ApproxPackingNumberCertificate P.before η s)
    (afterAtShift : ApproxPackingNumberCertificate P.after (η + P.radius) s)
    (afterAtEta : ApproxPackingNumberCertificate P.after η s)
    (beforeAtShift : ApproxPackingNumberCertificate P.before (η + P.radius) s) :
    beforeAtEta.value ≤ afterAtShift.value ∧
    afterAtEta.value ≤ beforeAtShift.value :=
  ⟨approxPackingNumber_transport P beforeAtEta afterAtShift,
    approxPackingNumber_transport P.reverse afterAtEta beforeAtShift⟩

/-- A stochastic kernel row viewed as a probability row. -/
def stochasticKernelRow (E : StochasticKernel α α) (x : α) : ProbabilityRow α where
  val := E.val x
  nonnegative := E.nonnegative x
  mass_one := E.row_mass_one x

/-- The rank-one reset kernel with every row equal to `ρ`. -/
def rankOneResetKernel (ρ : ProbabilityRow α) : StochasticKernel α α where
  val := fun _ y => ρ.val y
  nonnegative := fun _ y => ρ.nonnegative y
  row_mass_one := fun _ => ρ.mass_one

/-- Positive reset mixing: `E_h = (1-h)E + hJ_ρ`. -/
def positiveResetMix
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : StochasticKernel α α where
  val := fun x y => (1 - h) * E.val x y + h * ρ.val y
  nonnegative := by
    intro x y
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr h1) (E.nonnegative x y))
      (mul_nonneg h0 (ρ.nonnegative y))
  row_mass_one := by
    intro x
    unfold rowMass
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (1 - h) * rowMass (E.val x) + h * rowMass ρ.val = 1
    rw [E.row_mass_one, ρ.mass_one]
    ring

/-- Reset mixing scales every pairwise kernel-row distance exactly. -/
theorem positiveResetMix_rowDistance
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (x x' : α) :
    rowDistance ((positiveResetMix E ρ h h0 h1).val x)
      ((positiveResetMix E ρ h h0 h1).val x') =
      (1 - h) * rowDistance (E.val x) (E.val x') := by
  unfold rowDistance
  have hsub : subRow ((positiveResetMix E ρ h h0 h1).val x)
      ((positiveResetMix E ρ h h0 h1).val x') =
      scaleRow (1 - h) (subRow (E.val x) (E.val x')) := by
    funext y
    simp [positiveResetMix, subRow, scaleRow]
    ring
  rw [hsub, tv_scale_of_nonneg (1 - h) (sub_nonneg.mpr h1)]

/-- Action of a reset mixture on a probability row. -/
theorem rowMul_positiveResetMix
    (E : StochasticKernel α α) (ρ μ : ProbabilityRow α) (h : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    rowMul μ.val (positiveResetMix E ρ h h0 h1).val =
      fun y => (1 - h) * rowMul μ.val E.val y + h * ρ.val y := by
  classical
  funext y
  unfold rowMul positiveResetMix
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hleft : (∑ x, μ.val x * ((1 - h) * E.val x y)) =
      (1 - h) * ∑ x, μ.val x * E.val x y := by
    calc
      (∑ x, μ.val x * ((1 - h) * E.val x y)) =
          ∑ x, (1 - h) * (μ.val x * E.val x y) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (1 - h) * ∑ x, μ.val x * E.val x y := by
            rw [Finset.mul_sum]
  have hright : (∑ x, μ.val x * (h * ρ.val y)) = h * ρ.val y := by
    rw [← Finset.sum_mul]
    change rowMass μ.val * (h * ρ.val y) = h * ρ.val y
    rw [μ.mass_one]
    ring
  rw [hleft, hright]

/-- Reset mixing scales action distance and hence has coefficient at most
`1-h` without any contractivity hypothesis on the source kernel. -/
theorem positiveResetMix_actionDistance
    (E : StochasticKernel α α) (ρ μ ν : ProbabilityRow α) (h : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    rowDistance
        (rowMul μ.val (positiveResetMix E ρ h h0 h1).val)
        (rowMul ν.val (positiveResetMix E ρ h h0 h1).val) =
      (1 - h) * rowDistance (rowMul μ.val E.val) (rowMul ν.val E.val) := by
  unfold rowDistance
  rw [rowMul_positiveResetMix E ρ μ h h0 h1,
    rowMul_positiveResetMix E ρ ν h h0 h1]
  have hsub : subRow
      (fun y => (1 - h) * rowMul μ.val E.val y + h * ρ.val y)
      (fun y => (1 - h) * rowMul ν.val E.val y + h * ρ.val y) =
      scaleRow (1 - h)
        (subRow (rowMul μ.val E.val) (rowMul ν.val E.val)) := by
    funext y
    simp [subRow, scaleRow]
    ring
  rw [hsub, tv_scale_of_nonneg (1 - h) (sub_nonneg.mpr h1)]

/-- Exact coefficient scaling under positive reset mixing. -/
def positiveResetMixExactCoefficient
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h c : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (cert : ExactContractionCoefficient E c) :
    ExactContractionCoefficient (positiveResetMix E ρ h h0 h1)
      ((1 - h) * c) where
  upper := by
    intro x y
    rw [positiveResetMix_rowDistance E ρ h h0 h1]
    exact mul_le_mul_of_nonneg_left (cert.upper x y) (sub_nonneg.mpr h1)
  left := cert.left
  right := cert.right
  attains := by
    rw [positiveResetMix_rowDistance E ρ h h0 h1, cert.attains]

/-- The mixed kernel lies within `h` of the source in maximum-row TV. -/
theorem positiveResetMix_distanceBound
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    StochasticKernelDistanceBound E (positiveResetMix E ρ h h0 h1) h := by
  intro x
  unfold rowDistance
  have hsub : subRow (E.val x) ((positiveResetMix E ρ h h0 h1).val x) =
      scaleRow h (subRow (E.val x) ρ.val) := by
    funext y
    simp [positiveResetMix, subRow, scaleRow]
    ring
  rw [hsub, tv_scale_of_nonneg h h0]
  have hprob := rowDistance_probability_le_one
    (stochasticKernelRow E x) ρ
  simpa [stochasticKernelRow, rowDistance] using
    mul_le_mul_of_nonneg_left hprob h0

/-- Pointwise exact radius formula against the source kernel. -/
theorem positiveResetMix_rowDistance_from_source
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (x : α) :
    rowDistance (E.val x) ((positiveResetMix E ρ h h0 h1).val x) =
      h * rowDistance (E.val x) ρ.val := by
  unfold rowDistance
  have hsub : subRow (E.val x) ((positiveResetMix E ρ h h0 h1).val x) =
      scaleRow h (subRow (E.val x) ρ.val) := by
    funext y
    simp [positiveResetMix, subRow, scaleRow]
    ring
  rw [hsub, tv_scale_of_nonneg h h0]

/-- An attaining source-to-reset row supplies the advertised exact
`d∞(E,E_h)=h d∞(E,Jρ)` certificate. -/
def positiveResetMixExactDistance
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h d : Rat)
    (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (cert : ExactKernelDistance E.val (rankOneResetKernel ρ).val d) :
    ExactKernelDistance E.val (positiveResetMix E ρ h h0 h1).val (h * d) where
  upper := by
    intro x
    rw [positiveResetMix_rowDistance_from_source E ρ h h0 h1]
    exact mul_le_mul_of_nonneg_left (cert.upper x) h0
  witness := cert.witness
  attains := by
    rw [positiveResetMix_rowDistance_from_source E ρ h h0 h1]
    have hc := cert.attains
    change rowDistance (E.val cert.witness) ρ.val = d at hc
    rw [hc]

/-- Positive reset weights make every entry positive when the reset law has
full support. -/
theorem positiveResetMix_entry_positive
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h : Rat)
    (hpos : 0 < h) (h1 : h ≤ 1) (hρ : ∀ y, 0 < ρ.val y) :
    ∀ x y, 0 < (positiveResetMix E ρ h (le_of_lt hpos) h1).val x y := by
  intro x y
  have hleft : 0 ≤ (1 - h) * E.val x y :=
    mul_nonneg (sub_nonneg.mpr h1) (E.nonnegative x y)
  have hright : 0 < h * ρ.val y := mul_pos hpos (hρ y)
  exact add_pos_of_nonneg_of_pos hleft hright

/-- The actual unrestricted-collapse contraction certificate. -/
def positiveResetMixContractive
    (E : StochasticKernel α α) (ρ : ProbabilityRow α) (h : Rat)
    (hpos : 0 < h) (h1 : h ≤ 1) :
    ContractiveCompletion (positiveResetMix E ρ h (le_of_lt hpos) h1) where
  coefficient := 1 - h
  nonnegative := sub_nonneg.mpr h1
  strict := by linarith
  boundsRows := by
    intro x y
    rw [positiveResetMix_rowDistance E ρ h (le_of_lt hpos) h1]
    have hprob := rowDistance_probability_le_one
      (stochasticKernelRow E x) (stochasticKernelRow E y)
    simpa [stochasticKernelRow] using
      mul_le_mul_of_nonneg_left hprob (sub_nonneg.mpr h1)
  contracts := by
    intro μ ν
    rw [positiveResetMix_actionDistance E ρ μ ν h (le_of_lt hpos) h1]
    have hcontract := rowDistance_stochastic_right_contraction μ.val ν.val E
    exact mul_le_mul_of_nonneg_left hcontract (sub_nonneg.mpr h1)

/-- For every positive radius, a full-support reset mixture is strictly
contractive, entrywise positive, and lies inside that radius.  This is the
quantified unrestricted construction missing from a caller-supplied target
certificate. -/
theorem positiveResetMix_arbitrarily_small_collapse
    (E : StochasticKernel α α) (ρ : ProbabilityRow α)
    (hρ : ∀ y, 0 < ρ.val y) (ε : Rat) (hε : 0 < ε) :
    ∃ (h : Rat) (h0 : 0 ≤ h) (h1 : h ≤ 1),
      0 < h ∧ h ≤ ε ∧
      StochasticKernelDistanceBound E (positiveResetMix E ρ h h0 h1) ε ∧
      (∀ x y, 0 < (positiveResetMix E ρ h h0 h1).val x y) ∧
      ¬ Nonempty (ExactMultiplicityWitness (positiveResetMix E ρ h h0 h1)) := by
  let h : Rat := if ε ≤ 1 then ε / 2 else 1 / 2
  have hhpos : 0 < h := by
    dsimp [h]
    split_ifs <;> nlinarith
  have hhle : h ≤ 1 := by
    dsimp [h]
    split_ifs with he <;> nlinarith
  have hhradius : h ≤ ε := by
    dsimp [h]
    split_ifs with he <;> nlinarith
  refine ⟨h, le_of_lt hhpos, hhle, hhpos, hhradius, ?_, ?_, ?_⟩
  · intro x
    exact le_trans
      (positiveResetMix_distanceBound E ρ h (le_of_lt hhpos) hhle x)
      hhradius
  · exact positiveResetMix_entry_positive E ρ h hhpos hhle hρ
  · rintro ⟨M⟩
    exact no_exactMultiplicity_of_contractive _
      (positiveResetMixContractive E ρ h hhpos hhle) M

/-- Closed-class-preserving perturbation certificate.  The source and target
geometries are finite certificate inputs, not constructed from arbitrary
kernels here.  Both are required to identify their recurrent classes with the
same typed family `classCarrier`; string receipts remain only inside the
underlying simplex certificates and carry no mathematical transport. -/
structure ClosedClassPreservingPerturbation
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (E F : StochasticKernel α α) where
  classCarrier : ι → α → Prop
  beforeGeometry : StationarySimplexGeometryCertificate E ι
  afterGeometry : StationarySimplexGeometryCertificate F ι
  beforeClassCarrier : beforeGeometry.simplex.classCarrier = classCarrier
  afterClassCarrier : afterGeometry.simplex.classCarrier = classCarrier

/-- Semantic CC-T6 persistence: the shared typed family consists of closed
communicating classes at both endpoints, extreme counts agree via the
constructed equivalences, and multiplicity is shared. -/
theorem CC_T6_closed_class_preserving_exact_multiplicity_iff
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (E F : StochasticKernel α α)
    (C : ClosedClassPreservingPerturbation (ι := ι) E F) :
    (∀ i, IsClosedCommunicatingClass E (C.classCarrier i) ∧
      IsClosedCommunicatingClass F (C.classCarrier i)) ∧
    Nat.card (Subtype (IsExtremeStationary E)) =
      Nat.card (Subtype (IsExtremeStationary F)) ∧
    (Nonempty (ExactMultiplicityWitness E) ↔
      Nonempty (ExactMultiplicityWitness F)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · rw [← C.beforeClassCarrier]
      exact C.beforeGeometry.simplex.classClosedRecurrent i
    · rw [← C.afterClassCarrier]
      exact C.afterGeometry.simplex.classClosedRecurrent i
  · have hcardE : Nat.card (Subtype (IsExtremeStationary E)) =
        Fintype.card ι := by
      exact C.beforeGeometry.extreme_count
    have hcardF : Nat.card (Subtype (IsExtremeStationary F)) =
        Fintype.card ι := by
      exact C.afterGeometry.extreme_count
    exact hcardE.trans hcardF.symm
  · exact C.beforeGeometry.multiplicityIffMultipleClasses.trans
      C.afterGeometry.multiplicityIffMultipleClasses.symm

/-- Proof-carrying unrestricted multiplicity-collapse receipt. -/
structure MultiplicityCollapseCertificate
    (E F : StochasticKernel α α) where
  perturbation : KernelPerturbation (α := α)
  endpoints : perturbation.before = E ∧ perturbation.after = F
  targetContractive : ContractiveCompletion F
  mechanism : String

/-- A certified strictly contractive target has no separated exact
multiplicity, regardless of how the source obtained multiplicity. -/
theorem collapseCertificate_no_exactMultiplicity
    (E F : StochasticKernel α α)
    (C : MultiplicityCollapseCertificate E F)
    (M : ExactMultiplicityWitness F) : False :=
  no_exactMultiplicity_of_contractive F C.targetContractive M


/-- Explicitly certificate-relative form retained for supplied targets. -/
theorem CC_T6_certificate_relative_collapse_no_exact_multiplicity
    (E F : StochasticKernel α α)
    (C : MultiplicityCollapseCertificate E F)
    (M : ExactMultiplicityWitness F) : False :=
  collapseCertificate_no_exactMultiplicity E F C M

/-- CC-T6 unrestricted branch: an actual entrywise-positive construction
exists at every positive radius and destroys exact multiplicity. -/
theorem CC_T6_unrestricted_collapse_no_exact_multiplicity
    (E : StochasticKernel α α) (ρ : ProbabilityRow α)
    (hρ : ∀ y, 0 < ρ.val y) (ε : Rat) (hε : 0 < ε) :
    ∃ (h : Rat) (h0 : 0 ≤ h) (h1 : h ≤ 1),
      0 < h ∧ h ≤ ε ∧
      StochasticKernelDistanceBound E (positiveResetMix E ρ h h0 h1) ε ∧
      (∀ x y, 0 < (positiveResetMix E ρ h h0 h1).val x y) ∧
      ¬ Nonempty (ExactMultiplicityWitness (positiveResetMix E ρ h h0 h1)) :=
  positiveResetMix_arbitrarily_small_collapse E ρ hρ ε hε

/-- Public exact reset-mixture geometry.  Both numerical identities are
returned as attaining certificates: the distance certificate retains a source
row attaining `d∞(E,Jρ)`, and the coefficient certificate retains a pair of
rows attaining `lambda(E)`.  Positivity and exact-multiplicity collapse are
kept in the same constructive reset branch. -/
theorem CC_T6_positive_reset_exact_geometry
    (E : StochasticKernel α α) (ρ : ProbabilityRow α)
    (h c d : Rat) (hpos : 0 < h) (h1 : h ≤ 1)
    (hρ : ∀ y, 0 < ρ.val y)
    (coefficientCert : ExactContractionCoefficient E c)
    (distanceCert : ExactKernelDistance
      E.val (rankOneResetKernel ρ).val d) :
    Nonempty (ExactKernelDistance E.val
        (positiveResetMix E ρ h (le_of_lt hpos) h1).val (h * d)) ∧
    Nonempty (ExactContractionCoefficient
        (positiveResetMix E ρ h (le_of_lt hpos) h1) ((1 - h) * c)) ∧
    (∀ x y, 0 < (positiveResetMix E ρ h (le_of_lt hpos) h1).val x y) ∧
    ¬ Nonempty
      (ExactMultiplicityWitness (positiveResetMix E ρ h (le_of_lt hpos) h1)) := by
  refine ⟨⟨positiveResetMixExactDistance E ρ h d (le_of_lt hpos) h1 distanceCert⟩,
    ⟨positiveResetMixExactCoefficient E ρ h c (le_of_lt hpos) h1 coefficientCert⟩,
    positiveResetMix_entry_positive E ρ h hpos h1 hρ, ?_⟩
  rintro ⟨M⟩
  exact no_exactMultiplicity_of_contractive _
    (positiveResetMixContractive E ρ h hpos h1) M

/-- Geometry-only CC-T5 surface. It is independent of an exact-multiplicity
witness and states count/dimension facts on the actual extreme set, fixed
subspace, and affine hull. -/
theorem CC_T5_stationary_simplex_geometry
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (E : StochasticKernel α α)
    (geometry : StationarySimplexGeometryCertificate E ι) :
    ((∀ i, IsClosedCommunicatingClass E
        (geometry.simplex.classCarrier i)) ∧
     (∀ i x, 0 < (geometry.simplex.extreme i).val x ↔
        geometry.simplex.classCarrier i x) ∧
     (∀ μ : ProbabilityRow α, ExactFixed E μ →
      ∃ weights : ProbabilityRow ι,
        μ.val = stationaryMixture weights geometry.simplex.extreme) ∧
     (∀ μ : ProbabilityRow α, ExactFixed E μ →
      ∀ w₁ w₂ : ProbabilityRow ι,
        μ.val = stationaryMixture w₁ geometry.simplex.extreme →
        μ.val = stationaryMixture w₂ geometry.simplex.extreme →
        w₁.val = w₂.val) ∧
     (∀ μ : ProbabilityRow α, ExactFixed E μ →
      ∀ weights : ProbabilityRow ι,
        μ.val = stationaryMixture weights geometry.simplex.extreme → ∀ i,
          weights.val i = @stationaryClassMass α _ μ
            (geometry.simplex.classCarrier i) (geometry.classDecidable i)) ∧
     (∀ π : ProbabilityRow α, IsExtremeStationary E π ↔
        ∃ i, π = geometry.simplex.extreme i) ∧
     Nat.card (Subtype (IsExtremeStationary E)) = Fintype.card ι ∧
     Module.finrank Rat (signedFixedSubspace E) = Fintype.card ι ∧
     Module.finrank Rat (affineSpan Rat (stationaryRows E)).direction =
       Fintype.card ι - 1 ∧
     (Nonempty (ExactMultiplicityWitness E) ↔ 2 ≤ Fintype.card ι)) := by
  exact ⟨geometry.simplex.classClosedRecurrent,
    geometry.simplex.extremeSupport,
    geometry.simplex.everyFixedDecomposes,
    geometry.simplex.decompositionUnique,
    geometry.weightsAreClassMasses,
    geometry.extremeIffClassLaw,
    geometry.extreme_count,
    geometry.signedFixedDimension_eq_card,
    geometry.stationaryAffineDimension_eq_card,
    geometry.multiplicityIffMultipleClasses⟩

/-- Public CC-T5 theorem surface. Geometry is exposed independently above;
the additional witness yields the exact coefficient-one consequence. -/
theorem CC_T5_stationary_simplex_and_exact_multiplicity_normal_form
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (E : StochasticKernel α α)
    (geometry : StationarySimplexGeometryCertificate E ι)
    (M : ExactMultiplicityWitness E)
    (c : Rat) (hcOne : c ≤ 1)
    (hcontract : ProbabilityContractionBound E c) :
    ((∀ i, IsClosedCommunicatingClass E
        (geometry.simplex.classCarrier i)) ∧
     (∀ i x, 0 < (geometry.simplex.extreme i).val x ↔
        geometry.simplex.classCarrier i x) ∧
     (∀ μ : ProbabilityRow α, ExactFixed E μ →
      ∃ weights : ProbabilityRow ι,
        μ.val = stationaryMixture weights geometry.simplex.extreme) ∧
     (∀ μ : ProbabilityRow α, ExactFixed E μ →
      ∀ w₁ w₂ : ProbabilityRow ι,
        μ.val = stationaryMixture w₁ geometry.simplex.extreme →
        μ.val = stationaryMixture w₂ geometry.simplex.extreme →
        w₁.val = w₂.val) ∧
     (∀ μ : ProbabilityRow α, ExactFixed E μ →
      ∀ weights : ProbabilityRow ι,
        μ.val = stationaryMixture weights geometry.simplex.extreme → ∀ i,
          weights.val i = @stationaryClassMass α _ μ
            (geometry.simplex.classCarrier i) (geometry.classDecidable i)) ∧
     (∀ π : ProbabilityRow α, IsExtremeStationary E π ↔
        ∃ i, π = geometry.simplex.extreme i) ∧
     -- Actual extreme count as the cardinal of the extreme-row subtype.
     Nat.card (Subtype (IsExtremeStationary E)) =
       Fintype.card ι ∧
     Module.finrank Rat (signedFixedSubspace E) = Fintype.card ι ∧
     Module.finrank Rat (affineSpan Rat
       (stationaryRows E)).direction = Fintype.card ι - 1 ∧
     (Nonempty (ExactMultiplicityWitness E) ↔ 2 ≤ Fintype.card ι)) ∧
    c = 1 := by
  exact ⟨CC_T5_stationary_simplex_geometry E geometry,
    exactMultiplicity_forces_coefficient_one E M c hcOne hcontract⟩

/-- Public CC-T6 transport surface for approximate multiplicity. -/
theorem CC_T6_separated_approximate_multiplicity_transport
    (P : KernelPerturbation (α := α)) {η s : Rat} {k : Nat}
    (h : HasSeparatedApproxMultiplicity P.before η s k) :
    HasSeparatedApproxMultiplicity P.after (η + P.radius) s k :=
  separatedApproxMultiplicity_transport P h

/-- Both perturbation orientations for separated approximate multiplicity. -/
theorem CC_T6_separated_approximate_multiplicity_two_orientations
    (P : KernelPerturbation (α := α)) {η s : Rat} {k : Nat}
    (hBefore : HasSeparatedApproxMultiplicity P.before η s k)
    (hAfter : HasSeparatedApproxMultiplicity P.after η s k) :
    HasSeparatedApproxMultiplicity P.after (η + P.radius) s k ∧
    HasSeparatedApproxMultiplicity P.before (η + P.radius) s k :=
  ⟨separatedApproxMultiplicity_transport P hBefore,
   separatedApproxMultiplicity_transport P.reverse hAfter⟩

end ConditioningClosure
