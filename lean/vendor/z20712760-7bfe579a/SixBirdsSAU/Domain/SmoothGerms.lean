import SixBirdsSAU.Domain.SmoothDivision
import Mathlib.Topology.Germ
import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.DSlope

namespace SixBirdsSAU.Domain.SmoothGerms

open Filter Set
open scoped Topology ContDiff

/-- Smoothness on an actual neighbourhood, rather than separate finite-order
neighbourhoods that may shrink with the derivative order. -/
def LocallySmooth (x : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ U : Set ℝ, U ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ f U

theorem LocallySmooth.of_global {x : ℝ} {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    LocallySmooth x f := ⟨univ, univ_mem, h.contDiffOn⟩

theorem LocallySmooth.differentiableAt {x : ℝ} {f : ℝ → ℝ} (h : LocallySmooth x f) :
    DifferentiableAt ℝ f x := by
  obtain ⟨U, neighbourhood, smooth⟩ := h
  exact ((smooth x (mem_of_mem_nhds neighbourhood)).contDiffAt neighbourhood).differentiableAt
    (by simp)

theorem LocallySmooth.add {x : ℝ} {f g : ℝ → ℝ}
    (hf : LocallySmooth x f) (hg : LocallySmooth x g) : LocallySmooth x (f + g) := by
  obtain ⟨U, hU, fU⟩ := hf
  obtain ⟨V, hV, gV⟩ := hg
  exact ⟨U ∩ V, inter_mem hU hV,
    (fU.mono inter_subset_left).add (gV.mono inter_subset_right)⟩

theorem LocallySmooth.mul {x : ℝ} {f g : ℝ → ℝ}
    (hf : LocallySmooth x f) (hg : LocallySmooth x g) : LocallySmooth x (f * g) := by
  obtain ⟨U, hU, fU⟩ := hf
  obtain ⟨V, hV, gV⟩ := hg
  exact ⟨U ∩ V, inter_mem hU hV,
    (fU.mono inter_subset_left).mul (gV.mono inter_subset_right)⟩

abbrev RawGerm (x : ℝ) := Filter.Germ (𝓝 x) ℝ

noncomputable instance (x : ℝ) : Algebra ℝ (RawGerm x) := Algebra.ofModule
  (fun r a b => Filter.Germ.inductionOn₂ a b (fun f g => by
    change (fun y => (r * f y) * g y : ℝ → ℝ) =
      (fun y => r * (f y * g y) : RawGerm x)
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall (fun y => mul_assoc _ _ _)))
  (fun r a b => Filter.Germ.inductionOn₂ a b (fun f g => by
    change (fun y => f y * (r * g y) : ℝ → ℝ) =
      (fun y => r * (f y * g y) : RawGerm x)
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall (fun y => by ring)))

@[simp] theorem raw_algebraMap (x r : ℝ) :
    algebraMap ℝ (RawGerm x) r = (fun _ : ℝ => r : RawGerm x) := by
  change (fun _ : ℝ => r * 1 : RawGerm x) = _
  simp only [mul_one]

/-- The genuine algebra of germs with a locally smooth representative. -/
noncomputable def smoothAlgebra (x : ℝ) : Subalgebra ℝ (RawGerm x) where
  carrier := {a | ∃ f : ℝ → ℝ, LocallySmooth x f ∧ (f : RawGerm x) = a}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  algebraMap_mem' r := ⟨fun _ => r, LocallySmooth.of_global contDiff_const,
    (raw_algebraMap x r).symm⟩

noncomputable abbrev SmoothGerm (x : ℝ) := smoothAlgebra x

noncomputable def ofFun (x : ℝ) (f : ℝ → ℝ) (smooth : LocallySmooth x f) : SmoothGerm x :=
  ⟨(f : RawGerm x), f, smooth, rfl⟩

@[elab_as_elim] theorem inductionOn {x : ℝ} (a : SmoothGerm x)
    {P : SmoothGerm x → Prop} (h : ∀ f smooth, P (ofFun x f smooth)) : P a := by
  obtain ⟨f, smooth, same⟩ := a.property
  have equal : ofFun x f smooth = a := Subtype.ext same
  rw [← equal]
  exact h f smooth

noncomputable def value (x : ℝ) : SmoothGerm x →ₐ[ℝ] ℝ where
  toFun a := a.val.value
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := (Filter.Germ.valueAddHom).map_add a.val b.val
  map_mul' a b := (Filter.Germ.valueMulHom).map_mul a.val b.val
  commutes' r := by
    change r * 1 = r
    exact mul_one r

/-- Derivative at the base point is well-defined under actual neighbourhood
equality, before restricting to smooth germs. -/
noncomputable def rawDerivative (x : ℝ) (a : RawGerm x) : ℝ :=
  a.liftOn (fun f => deriv f x) (fun _ _ equal => equal.deriv_eq)

noncomputable def derivative (x : ℝ) (a : SmoothGerm x) : ℝ := rawDerivative x a.val

@[simp] theorem value_ofFun (x : ℝ) (f : ℝ → ℝ) (smooth : LocallySmooth x f) :
    value x (ofFun x f smooth) = f x := rfl

@[simp] theorem derivative_ofFun (x : ℝ) (f : ℝ → ℝ) (smooth : LocallySmooth x f) :
    derivative x (ofFun x f smooth) = deriv f x := rfl

noncomputable def jet (x : ℝ) : SmoothGerm x →ₐ[ℝ] DualNumber ℝ where
  toFun a := ⟨value x a, derivative x a⟩
  map_zero' := by
    ext
    · exact (value x).map_zero
    · change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
      simp
  map_one' := by
    ext
    · exact (value x).map_one
    · change deriv (fun _ : ℝ => (1 : ℝ)) x = 0
      simp
  map_add' a b := by
    induction a using inductionOn with | h f hf =>
    induction b using inductionOn with | h g hg =>
    ext
    · exact (value x).map_add _ _
    · change deriv (f + g) x = deriv f x + deriv g x
      exact deriv_add hf.differentiableAt hg.differentiableAt
  map_mul' a b := by
    induction a using inductionOn with | h f hf =>
    induction b using inductionOn with | h g hg =>
    ext
    · exact (value x).map_mul _ _
    · change deriv (f * g) x = f x * deriv g x + deriv f x * g x
      rw [deriv_mul hf.differentiableAt hg.differentiableAt]
      ring
  commutes' r := by
    ext
    · exact (value x).commutes r
    · change deriv (fun _ : ℝ => r * 1) x = 0
      simp

@[simp] theorem jet_ofFun (x : ℝ) (f : ℝ → ℝ) (smooth : LocallySmooth x f) :
    jet x (ofFun x f smooth) = (⟨f x, deriv f x⟩ : DualNumber ℝ) := rfl


@[simp] theorem jet_fst (x : ℝ) (a : SmoothGerm x) : (jet x a).fst = value x a := rfl
@[simp] theorem jet_snd (x : ℝ) (a : SmoothGerm x) : (jet x a).snd = derivative x a := rfl

noncomputable def affine (x a b : ℝ) : SmoothGerm x :=
  ofFun x (fun t => a + b * (t - x))
    (LocallySmooth.of_global (contDiff_const.add
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))

@[simp] theorem affine_value (x a b : ℝ) : value x (affine x a b) = a := by
  simp [affine]

@[simp] theorem affine_derivative (x a b : ℝ) : derivative x (affine x a b) = b := by
  have differentiates : HasDerivAt (fun t : ℝ => a + b * (t - x)) b x := by
    simpa using (((hasDerivAt_id x).sub_const x).const_mul b).const_add a
  exact differentiates.deriv

theorem jet_surjective (x : ℝ) : Function.Surjective (jet x) := by
  intro y
  refine ⟨affine x y.fst y.snd, ?_⟩
  ext <;> simp

theorem value_surjective (x : ℝ) : Function.Surjective (value x) := by
  intro r
  exact ⟨affine x r 0, affine_value x r 0⟩

noncomputable def vanishingIdeal (x : ℝ) : Ideal (SmoothGerm x) := RingHom.ker (value x)

@[simp] theorem mem_vanishingIdeal (x : ℝ) (a : SmoothGerm x) :
    a ∈ vanishingIdeal x ↔ value x a = 0 := Iff.rfl

theorem vanishingIdeal_maximal (x : ℝ) : (vanishingIdeal x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (value x) (value_surjective x)

noncomputable def jetKernel (x : ℝ) : Ideal (SmoothGerm x) := RingHom.ker (jet x)

theorem mem_jetKernel (x : ℝ) (a : SmoothGerm x) :
    a ∈ jetKernel x ↔ value x a = 0 ∧ derivative x a = 0 := by
  change jet x a = 0 ↔ _
  constructor
  · intro zero
    exact ⟨congrArg TrivSqZeroExt.fst zero, congrArg TrivSqZeroExt.snd zero⟩
  · rintro ⟨valueZero, derivativeZero⟩
    ext <;> simp [valueZero, derivativeZero]

/-- The product rule proves this inclusion for the actual vanishing ideal.
The reverse inclusion requires the separate smooth Hadamard construction. -/
theorem vanishing_square_le_kernel (x : ℝ) : (vanishingIdeal x) ^ 2 ≤ jetKernel x := by
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  apply (mem_jetKernel x (a * b)).mpr
  have va : value x a = 0 := ha
  have vb : value x b = 0 := hb
  constructor
  · simp [map_mul, va, vb]
  · change (jet x (a * b)).snd = 0
    rw [map_mul, DualNumber.snd_mul]
    simp [va, vb]

noncomputable abbrev FirstJet (x : ℝ) := SmoothGerm x ⧸ (vanishingIdeal x) ^ 2

/-- The coefficient map from the genuine ideal-square quotient. -/
noncomputable def quotientJet (x : ℝ) : FirstJet x →ₐ[ℝ] DualNumber ℝ :=
  Ideal.Quotient.liftₐ ((vanishingIdeal x) ^ 2) (jet x)
    (fun _ ha => vanishing_square_le_kernel x ha)

@[simp] theorem quotientJet_mk (x : ℝ) (a : SmoothGerm x) :
    quotientJet x (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) a) = jet x a := rfl

theorem quotientJet_surjective (x : ℝ) : Function.Surjective (quotientJet x) := by
  intro y
  obtain ⟨a, rfl⟩ := jet_surjective x y
  exact ⟨Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) a, rfl⟩

/-- The algebraic factorization half of the full source theorem holds without
assuming that the ideal-square quotient is already the dual-number algebra. -/
theorem algebraic_audit_factorization (x : ℝ) {M : Type u} [Semiring M] [Algebra ℝ M]
    (audit : SmoothGerm x →ₐ[ℝ] M)
    (killsSquare : ∀ a ∈ (vanishingIdeal x) ^ 2, audit a = 0) :
    ∃! descended : FirstJet x →ₐ[ℝ] M,
      descended.comp (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2)) = audit := by
  refine ⟨Ideal.Quotient.liftₐ ((vanishingIdeal x) ^ 2) audit killsSquare,
    Ideal.Quotient.liftₐ_comp _ _ _, ?_⟩
  intro descended factorization
  apply Ideal.Quotient.algHom_ext
  exact factorization.trans (Ideal.Quotient.liftₐ_comp _ _ _).symm


theorem LocallySmooth.continuousAt {x : ℝ} {f : ℝ → ℝ} (h : LocallySmooth x f) :
    ContinuousAt f x := h.differentiableAt.continuousAt

theorem LocallySmooth.inv {x : ℝ} {f : ℝ → ℝ}
    (h : LocallySmooth x f) (nonzero : f x ≠ 0) :
    LocallySmooth x (fun t => (f t)⁻¹) := by
  have nearby : ∀ᶠ t in 𝓝 x, f t ≠ 0 := h.continuousAt.eventually_ne nonzero
  obtain ⟨U, neighbourhood, smooth⟩ := h
  exact ⟨U ∩ {t | f t ≠ 0}, inter_mem neighbourhood nearby,
    (smooth.mono inter_subset_left).inv (fun _ member => member.2)⟩

/-- Reciprocal germs establish the actual local-ring property. -/
theorem isUnit_iff_value_ne_zero (x : ℝ) (a : SmoothGerm x) :
    IsUnit a ↔ value x a ≠ 0 := by
  constructor
  · intro unit
    simpa only [isUnit_iff_ne_zero] using unit.map (value x)
  · induction a using inductionOn with | h f hf =>
    intro nonzero
    apply isUnit_iff_exists_inv.mpr
    refine ⟨ofFun x (fun t => (f t)⁻¹) (hf.inv nonzero), ?_⟩
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hf.continuousAt.eventually_ne nonzero] with t ht
    exact mul_inv_cancel₀ ht

instance (x : ℝ) : IsLocalRing (SmoothGerm x) :=
  IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add (by
    intro a b unit
    have sumNonzero := (isUnit_iff_value_ne_zero x (a + b)).mp unit
    by_cases aZero : value x a = 0
    · right
      apply (isUnit_iff_value_ne_zero x b).mpr
      intro bZero
      exact sumNonzero (by simp [map_add, aZero, bZero])
    · exact Or.inl ((isUnit_iff_value_ne_zero x a).mpr aZero))

/-- The linear version uses the same genuine ideal-square quotient. -/
theorem linear_audit_factorization (x : ℝ) {M : Type u} [AddCommGroup M] [Module ℝ M]
    (audit : SmoothGerm x →ₗ[ℝ] M)
    (killsSquare : ∀ a ∈ (vanishingIdeal x) ^ 2, audit a = 0) :
    ∃! descended : FirstJet x →ₗ[ℝ] M,
      descended.comp (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2)).toLinearMap = audit := by
  let square := (vanishingIdeal x) ^ 2
  let reduced := square.restrictScalars ℝ
  have kills : reduced ≤ audit.ker := killsSquare
  let scalarEquiv := Submodule.Quotient.restrictScalarsEquiv ℝ square
  let descended := (reduced.liftQ audit kills).comp scalarEquiv.symm.toLinearMap
  have factorization : descended.comp (Ideal.Quotient.mkₐ ℝ square).toLinearMap = audit := by
    ext a
    rfl
  refine ⟨descended, factorization, ?_⟩
  intro other otherFactorization
  apply LinearMap.ext
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ square q
  exact congrArg (fun f : SmoothGerm x →ₗ[ℝ] M => f a)
    (otherFactorization.trans factorization.symm)

/-- The Hadamard integral and a smooth cutoff establish division on an actual
neighbourhood, with no additional division hypothesis. -/
theorem LocallySmooth.dividedDifference {x : ℝ} {f : ℝ → ℝ} (h : LocallySmooth x f) :
    LocallySmooth x (dslope f x) := by
  obtain ⟨U, neighbourhood, smooth⟩ := h
  obtain ⟨g, globallySmooth, equal⟩ :=
    SmoothDivision.exists_global_smooth_representative neighbourhood smooth
  have equality := SmoothDivision.dslope_eventuallyEq equal
  refine ⟨{t | dslope f x t = dslope g x t}, equality.symm, ?_⟩
  exact (SmoothDivision.contDiff_dslope globallySmooth x).contDiffOn.congr
    (fun _ member => member)

/-- Actual smooth Hadamard division proves the missing reverse inclusion. -/
theorem jetKernel_eq_square (x : ℝ) : jetKernel x = (vanishingIdeal x) ^ 2 := by
  apply le_antisymm
  · intro a kernel
    induction a using inductionOn with | h f hf =>
    obtain ⟨valueZero, derivativeZero⟩ := (mem_jetKernel x (ofFun x f hf)).mp kernel
    change f x = 0 at valueZero
    change deriv f x = 0 at derivativeZero
    let g := ofFun x (dslope f x) hf.dividedDifference
    have gVanishing : g ∈ vanishingIdeal x := by
      change dslope f x x = 0
      rw [dslope_same]
      exact derivativeZero
    have coordinateVanishing : affine x 0 1 ∈ vanishingIdeal x := by
      simp
    have factors : ofFun x f hf = affine x 0 1 * g := by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      apply Eventually.of_forall
      intro t
      change f t = (0 + 1 * (t - x)) * dslope f x t
      have formula := sub_smul_dslope f x t
      simpa only [smul_eq_mul, valueZero, sub_zero, zero_add, one_mul] using formula.symm
    rw [factors, pow_two]
    exact Ideal.mul_mem_mul coordinateVanishing gVanishing
  · exact vanishing_square_le_kernel x

/-- The actual smooth first-jet algebra, with its actual value and derivative readout. -/
noncomputable def firstJetEquiv (x : ℝ) : FirstJet x ≃ₐ[ℝ] DualNumber ℝ :=
  (Ideal.quotientEquivAlgOfEq ℝ (jetKernel_eq_square x).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (jet_surjective x))

@[simp] theorem firstJetEquiv_mk (x : ℝ) (a : SmoothGerm x) :
    firstJetEquiv x (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) a) =
      (⟨value x a, derivative x a⟩ : DualNumber ℝ) := by
  simp [firstJetEquiv]
  rfl

/-- Source-facing equivalence together with the specified map on every germ. -/
theorem smooth_first_jet_quotient (x : ℝ) :
    ∃ equivalence : FirstJet x ≃ₐ[ℝ] DualNumber ℝ,
      ∀ a : SmoothGerm x,
        equivalence (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) a) =
          (⟨value x a, derivative x a⟩ : DualNumber ℝ) :=
  ⟨firstJetEquiv x, firstJetEquiv_mk x⟩

/-- The same concrete quotient supports every linear audit, every algebraic audit,
and the derivative coefficient readout. -/
theorem universal_first_jet_audit (x : ℝ) :
    (∀ (M : Type u) [AddCommGroup M] [Module ℝ M]
      (audit : SmoothGerm x →ₗ[ℝ] M),
      (∀ a ∈ (vanishingIdeal x) ^ 2, audit a = 0) →
      ∃! descended : FirstJet x →ₗ[ℝ] M,
        descended.comp (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2)).toLinearMap = audit) ∧
    (∀ (M : Type v) [Semiring M] [Algebra ℝ M]
      (audit : SmoothGerm x →ₐ[ℝ] M),
      (∀ a ∈ (vanishingIdeal x) ^ 2, audit a = 0) →
      ∃! descended : FirstJet x →ₐ[ℝ] M,
        descended.comp (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2)) = audit) ∧
    ∃ equivalence : FirstJet x ≃ₐ[ℝ] DualNumber ℝ,
      ∀ a : SmoothGerm x,
        equivalence (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) a) =
          (⟨value x a, derivative x a⟩ : DualNumber ℝ) := by
  exact ⟨fun _ _ _ audit kills => linear_audit_factorization x audit kills,
    fun _ _ _ audit kills => algebraic_audit_factorization x audit kills,
    smooth_first_jet_quotient x⟩

/-- The square ideal consists exactly of second-order error germs. -/
theorem mem_square_iff (x : ℝ) (a : SmoothGerm x) :
    a ∈ (vanishingIdeal x) ^ 2 ↔ value x a = 0 ∧ derivative x a = 0 := by
  rw [← jetKernel_eq_square]
  exact mem_jetKernel x a

/-- Subtracting the actual affine first-order part leaves a second-order error. -/
theorem first_order_remainder (x : ℝ) (a : SmoothGerm x) :
    a - affine x (value x a) (derivative x a) ∈ (vanishingIdeal x) ^ 2 := by
  apply (mem_square_iff x _).mpr
  constructor
  · simp
  · change (jet x (a - affine x (value x a) (derivative x a))).snd = 0
    rw [map_sub]
    simp

/-- A genuine first-order direction survives the actual quotient. -/
theorem coordinate_class_ne_zero (x : ℝ) :
    Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) (affine x 0 1) ≠ 0 := by
  intro zero
  have coefficient := congrArg (fun q : FirstJet x => (firstJetEquiv x q).snd) zero
  change (firstJetEquiv x (Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2)
    (affine x 0 1))).snd = (firstJetEquiv x 0).snd at coefficient
  rw [firstJetEquiv_mk, map_zero] at coefficient
  simp at coefficient

/-- Its square is erased, as required for a first-order quotient. -/
theorem coordinate_square_class_zero (x : ℝ) :
    Ideal.Quotient.mkₐ ℝ ((vanishingIdeal x) ^ 2) ((affine x 0 1) ^ 2) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (mem_square_iff x _).mpr
  constructor
  · simp
  · change (jet x ((affine x 0 1) ^ 2)).snd = 0
    rw [map_pow, pow_two, DualNumber.snd_mul]
    simp

/-- Even the actual smooth-germ algebra cannot recover derivatives from value alone. -/
theorem value_only_cannot_recover_derivative (x : ℝ) :
    ¬ ∃ extract : ℝ → ℝ, ∀ a : SmoothGerm x, extract (value x a) = derivative x a := by
  rintro ⟨extract, recovers⟩
  have zero := recovers (affine x 0 0)
  have one := recovers (affine x 0 1)
  simp only [affine_value, affine_derivative] at zero one
  exact zero_ne_one (zero.symm.trans one)

end SixBirdsSAU.Domain.SmoothGerms
