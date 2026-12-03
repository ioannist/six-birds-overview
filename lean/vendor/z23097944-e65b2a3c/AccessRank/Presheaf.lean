import AccessRank.Core
import Mathlib.LinearAlgebra.Quotient.Basic

namespace AccessRank

universe u v

/-- D2-D4: a contravariant family of finite-dimensional rational state spaces
on a poset of contexts, with identity and composition laws. -/
structure StatePresheaf {P : Type u} [PartialOrder P] (V : P → Type v)
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)] where
  res : ∀ {W U : P}, W ≤ U → V U →ₗ[ℚ] V W
  res_id : ∀ U, res (W := U) (U := U) le_rfl = LinearMap.id
  res_comp : ∀ {X W U : P} (hXW : X ≤ W) (hWU : W ≤ U),
    (res hXW).comp (res hWU) = res (hXW.trans hWU)

/-- D2-D4: pointwise composition of state restrictions. -/
theorem StatePresheaf.res_twice {P : Type u} [PartialOrder P]
    {V : P → Type v} [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)] (S : StatePresheaf V)
    {X W U : P} (hXW : X ≤ W) (hWU : W ≤ U) (x : V U) :
    S.res hXW (S.res hWU x) = S.res (hXW.trans hWU) x := by
  simpa only [LinearMap.comp_apply] using
    congrArg (fun f : V U →ₗ[ℚ] V X => f x) (S.res_comp hXW hWU)

/-- D2-D4: admitted probes at each context, together with the exact kernel
compatibility condition needed to descend state restrictions. -/
structure AccessPresheaf {P : Type u} [PartialOrder P] (V : P → Type v)
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)] where
  state : StatePresheaf V
  presentation : ∀ U, LinearAccess (V U)
  compatible : ∀ {W U : P} (h : W ≤ U),
    (presentation U).readout.ker ≤
      ((presentation W).readout.comp (state.res h)).ker

/-- D2-D4: compatibility induces a linear restriction on access quotients. -/
noncomputable def AccessPresheaf.quotientRes {P : Type u} [PartialOrder P]
    {V : P → Type v} [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)] (S : AccessPresheaf V)
    {W U : P} (h : W ≤ U) :
    (S.presentation U).accessQuotient →ₗ[ℚ]
      (S.presentation W).accessQuotient :=
  (S.presentation U).readout.ker.mapQ (S.presentation W).readout.ker (S.state.res h) (by
    intro x hx
    exact S.compatible h hx)

end AccessRank
