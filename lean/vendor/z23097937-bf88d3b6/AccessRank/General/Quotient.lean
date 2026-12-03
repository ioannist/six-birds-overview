import AccessRank.Core
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

namespace AccessRank.General

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  (A : LinearAccess V)

/-- T0.1: the access quotient is linearly equivalent to the reached readout image. -/
noncomputable def accessQuotientEquivRange :
    A.accessQuotient ≃ₗ[ℚ] A.reachedImage := A.readout.quotKerEquivRange

/-- T0.1: access rank is the readout rank, with rank–nullity. -/
theorem accessRank_rankNullity :
    A.accessRank = Module.finrank ℚ A.readout.range ∧
      A.accessRank + Module.finrank ℚ A.readout.ker = Module.finrank ℚ V := by
  constructor
  · exact A.accessRank_eq_readout_range
  · rw [A.accessRank_eq_readout_range]
    exact LinearMap.finrank_range_add_finrank_ker A.readout

/-- T0.1: the observational quotient itself has access dimension. -/
theorem accessQuotient_finrank :
    Module.finrank ℚ A.accessQuotient = A.accessRank := by
  rw [A.accessRank_eq_readout_range]
  exact (accessQuotientEquivRange A).finrank_eq

/-- T0.2: the kernel of the readout is the common kernel of its probes. -/
theorem readout_ker_eq_iInf : A.readout.ker = ⨅ i, (A.probes i).ker := by
  ext v
  simp [LinearAccess.readout, LinearMap.mem_ker, funext_iff]

/-- T0.2: a linear target is accessible exactly when it kills all
observationally invisible states. -/
theorem mem_accessSpace_iff_ker_le (f : Module.Dual ℚ V) :
    f ∈ A.accessSpace ↔ A.readout.ker ≤ f.ker := by
  constructor
  · intro hf v hv
    have hco : v ∈ A.accessSpace.dualCoannihilator := by
      change v ∈ (A.accessSpace.dualCoannihilator : Set V)
      rw [LinearAccess.accessSpace, Submodule.coe_dualCoannihilator_span]
      intro g hg
      obtain ⟨i, rfl⟩ := hg
      exact congrArg (fun y : A.Probe → ℚ => y i) hv
    exact (Submodule.mem_dualCoannihilator v).mp hco f hf
  · intro h
    change f ∈ Submodule.span ℚ (Set.range A.probes)
    rw [readout_ker_eq_iInf] at h
    exact mem_span_of_iInf_ker_le_ker h

/-- T0.2: kernel inclusion is equivalent to a linear factor through the
ambient readout space. The factor is extended from the reached image. -/
theorem ker_le_iff_linear_factor (f : Module.Dual ℚ V) :
    A.readout.ker ≤ f.ker ↔
      ∃ g : (A.Probe → ℚ) →ₗ[ℚ] ℚ, f = g.comp A.readout := by
  constructor
  · intro h
    let qf : A.accessQuotient →ₗ[ℚ] ℚ := A.readout.ker.liftQ f h
    let rf : A.reachedImage →ₗ[ℚ] ℚ :=
      qf.comp ((accessQuotientEquivRange A).symm.toLinearMap)
    obtain ⟨g, hg⟩ := rf.exists_extend
    refine ⟨g, ?_⟩
    ext v
    have he := congrArg (fun t : A.reachedImage →ₗ[ℚ] ℚ =>
      t ⟨A.readout v, ⟨v, rfl⟩⟩) hg
    change g (A.readout v) = rf ⟨A.readout v, ⟨v, rfl⟩⟩ at he
    change f v = g (A.readout v)
    rw [he]
    simp [rf, qf, accessQuotientEquivRange,
      LinearMap.quotKerEquivRange_symm_apply_image]
  · rintro ⟨g, rfl⟩
    intro v hv
    change g (A.readout v) = 0
    rw [LinearMap.mem_ker] at hv
    simp [hv]

/-- T0.2: exact three-way linear identifiability criterion. -/
theorem target_identifiable_iff (f : Module.Dual ℚ V) :
    f ∈ A.accessSpace ↔
      A.readout.ker ≤ f.ker ∧
        ∃ g : (A.Probe → ℚ) →ₗ[ℚ] ℚ, f = g.comp A.readout := by
  rw [mem_accessSpace_iff_ker_le, ker_le_iff_linear_factor]
  tauto

/-- T0.2 / J1: for the underlying functions, fiber constancy is exactly
factorization through the reached set, as in P1 LDML-T1. -/
theorem set_factor_adapter {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (B : LinearAccess (W))
    (f : Module.Dual ℚ (W)) :
    LessMore.FiberConstant (fun v : W => B.readout v)
      (fun v : W => f v) ↔
      LessMore.FactorsThrough (fun v : W => B.readout v)
        (fun v : W => f v) :=
  LessMore.fiberConstant_iff_factorsThrough
    (fun v : W => B.readout v) (fun v : W => f v)

/-- A linear target is constant on readout fibers exactly when it kills the
readout kernel. This is the precise bridge between P1's relation and D2's. -/
theorem fiberConstant_iff_ker_le (f : Module.Dual ℚ V) :
    (∀ x y : V, A.readout x = A.readout y → f x = f y) ↔
      A.readout.ker ≤ f.ker := by
  constructor
  · intro h v hv
    have hzero : A.readout v = A.readout (0 : V) := by
      simpa [LinearMap.mem_ker] using hv
    have hf := h v 0 hzero
    simpa [LinearMap.mem_ker] using hf
  · intro h x y hxy
    have hd : x - y ∈ A.readout.ker := by
      change A.readout (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hf := h hd
    change f (x - y) = 0 at hf
    rw [map_sub, sub_eq_zero] at hf
    exact hf

/-- P1's set factor on the reached image agrees pointwise with every
linear D2 factor restricted to that image. -/
theorem p1_factor_agrees_with_linear {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : LinearAccess (W)) (f : Module.Dual ℚ (W))
    (g : (B.Probe → ℚ) →ₗ[ℚ] ℚ)
    (hg : f = g.comp B.readout)
    (pbar : SixBirdsIII.ImageOf (fun v : W => B.readout v) → ℚ)
    (hpbar : ∀ v, pbar (SixBirdsIII.qImage
      (fun x : W => B.readout x) v) = f v) :
    ∀ y, pbar y = g y.1 := by
  intro y
  rcases y.2 with ⟨v, hv⟩
  have hy : SixBirdsIII.qImage (fun x : W => B.readout x) v = y := by
    apply Subtype.ext
    exact hv
  subst y
  rw [hpbar v]
  exact congrArg (fun h : Module.Dual ℚ (W) => h v) hg

/-- Given D2's kernel criterion, P1 supplies its set-level factor; D2's
linear factor has exactly the same values on every reached readout. -/
theorem p1_supplied_factor_agrees {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : LinearAccess (W)) (f : Module.Dual ℚ (W))
    (hker : B.readout.ker ≤ f.ker) :
    ∃ (pbar : SixBirdsIII.ImageOf
        (fun v : W => B.readout v) → ℚ)
      (g : (B.Probe → ℚ) →ₗ[ℚ] ℚ),
      (∀ v, pbar (SixBirdsIII.qImage
        (fun x : W => B.readout x) v) = f v) ∧
      f = g.comp B.readout ∧
      ∀ y, pbar y = g y.1 := by
  have hconstant : LessMore.FiberConstant
      (fun v : W => B.readout v)
      (fun v : W => f v) :=
    (fiberConstant_iff_ker_le B f).mpr hker
  obtain ⟨pbar, hpbar⟩ :=
    (LessMore.fiberConstant_iff_factorsThrough
      (fun v : W => B.readout v)
      (fun v : W => f v)).mp hconstant
  obtain ⟨g, hg⟩ := (ker_le_iff_linear_factor B f).mp hker
  exact ⟨pbar, g, hpbar, hg, p1_factor_agrees_with_linear B f g hg pbar hpbar⟩

/-- T0.2 is P1 LDML-T1 with the extra conclusion that the factor extends
linearly from the reached image to the ambient readout space. -/
theorem p1_linear_refinement {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : LinearAccess (W)) (f : Module.Dual ℚ (W)) :
    LessMore.FactorsThrough (fun v : W => B.readout v)
      (fun v : W => f v) ↔
      f ∈ B.accessSpace ∧
        ∃ g : (B.Probe → ℚ) →ₗ[ℚ] ℚ,
          f = g.comp B.readout := by
  rw [← set_factor_adapter B f]
  rw [show LessMore.FiberConstant
      (fun v : W => B.readout v)
      (fun v : W => f v) ↔ B.readout.ker ≤ f.ker from
    fiberConstant_iff_ker_le B f]
  rw [← mem_accessSpace_iff_ker_le B f]
  constructor
  · intro hf
    exact ⟨hf, (ker_le_iff_linear_factor B f).mp
      ((mem_accessSpace_iff_ker_le B f).mp hf)⟩
  · exact And.left

/-- T0.3: rank cannot exceed the number of probes or the state dimension. -/
theorem accessRank_bounds :
    A.accessRank ≤ Fintype.card A.Probe ∧
      A.accessRank ≤ Module.finrank ℚ V := by
  constructor
  · rw [A.accessRank_eq_readout_range]
    exact (Submodule.finrank_le _).trans (by simp)
  · rw [A.accessRank_eq_readout_range]
    exact LinearMap.finrank_range_le A.readout

/-- T0.3: one nonzero coordinate probe on a state space of dimension
`n + 1`, repeated `k + 1` times. -/
def repeatedFirstProbe (n k : ℕ) : LinearAccess (Fin (n + 1) → ℚ) where
  Probe := Fin (k + 1)
  probes _ :=
    { toFun := fun v => v 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- T0.3: the probe count and state dimension can each exceed access rank
by an arbitrarily prescribed finite gap. -/
theorem repeatedFirstProbe_gaps (n k : ℕ) :
    (repeatedFirstProbe n k).accessRank = 1 ∧
      Fintype.card (repeatedFirstProbe n k).Probe = k + 1 ∧
      Module.finrank ℚ (Fin (n + 1) → ℚ) = n + 1 := by
  let ℓ : Module.Dual ℚ (Fin (n + 1) → ℚ) :=
    { toFun := fun v => v 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hr : Set.range (repeatedFirstProbe n k).probes = {ℓ} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_singleton_iff.mpr rfl
    · intro hf
      refine ⟨(0 : Fin (k + 1)), ?_⟩
      exact Set.mem_singleton_iff.mp hf |>.symm
  have hn : ℓ ≠ 0 := by
    intro h
    have he := congrArg (fun f : Module.Dual ℚ (Fin (n + 1) → ℚ) =>
      f (fun i => if i = 0 then 1 else 0)) h
    norm_num [ℓ] at he
  constructor
  · change Module.finrank ℚ (Submodule.span ℚ (Set.range (repeatedFirstProbe n k).probes)) = 1
    rw [hr]
    exact finrank_span_singleton hn
  constructor
  · simp [repeatedFirstProbe]
  · simp

end AccessRank.General
