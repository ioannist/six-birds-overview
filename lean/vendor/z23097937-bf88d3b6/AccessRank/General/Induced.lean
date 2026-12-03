import AccessRank.Presheaf
import Mathlib.Tactic

namespace AccessRank.General

universe u v

variable {P : Type u} [PartialOrder P] {V : P → Type v}
  [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
  [∀ U, FiniteDimensional ℚ (V U)]

/-- T2.1: the access-quotient projection at a context. -/
def accessProjection (A : ∀ U, LinearAccess (V U)) (U : P) :
    V U →ₗ[ℚ] (A U).accessQuotient := (A U).readout.ker.mkQ

/-- T2.1: compatibility is exactly the condition for a linear induced
restriction on the observational quotients. -/
theorem compatible_iff_induced (S : StatePresheaf V)
    (A : ∀ U, LinearAccess (V U)) {W U : P} (h : W ≤ U) :
    (A U).readout.ker ≤ ((A W).readout.comp (S.res h)).ker ↔
      ∃ q : (A U).accessQuotient →ₗ[ℚ] (A W).accessQuotient,
        q.comp (accessProjection A U) =
          (accessProjection A W).comp (S.res h) := by
  constructor
  · intro hc
    refine ⟨(A U).readout.ker.mapQ (A W).readout.ker (S.res h) ?_, ?_⟩
    · intro x hx
      exact hc hx
    · ext x
      rfl
  · rintro ⟨q, hq⟩ x hx
    change (A W).readout (S.res h x) = 0
    have he := congrArg (fun f : V U →ₗ[ℚ] (A W).accessQuotient => f x) hq
    have hz : (accessProjection A U) x = 0 := by
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp only [LinearMap.comp_apply, hz, map_zero] at he
    exact (Submodule.Quotient.mk_eq_zero _).mp he.symm

/-- T2.1: the induced restriction is unique because the access projection
is surjective. -/
theorem induced_unique (A : ∀ U, LinearAccess (V U)) {W U : P}
    (q q' : (A U).accessQuotient →ₗ[ℚ] (A W).accessQuotient)
    (h : q.comp (accessProjection A U) = q'.comp (accessProjection A U)) :
    q = q' := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (A U).readout.ker x
  exact congrArg (fun f : V U →ₗ[ℚ] (A W).accessQuotient => f v) h

/-- T2.1: quotient restrictions obey the identity presheaf law. -/
theorem quotientRes_id (S : AccessPresheaf V) (U : P) :
    S.quotientRes (W := U) (U := U) le_rfl = LinearMap.id := by
  apply induced_unique S.presentation
  ext x
  simp [accessProjection, AccessPresheaf.quotientRes, S.state.res_id]

/-- T2.1: quotient restrictions obey the composition presheaf law. -/
theorem quotientRes_comp (S : AccessPresheaf V) {X W U : P}
    (hXW : X ≤ W) (hWU : W ≤ U) :
    (S.quotientRes hXW).comp (S.quotientRes hWU) =
      S.quotientRes (hXW.trans hWU) := by
  apply induced_unique S.presentation
  ext x
  simp only [LinearMap.comp_apply]
  simp [accessProjection, AccessPresheaf.quotientRes, Submodule.mapQ_apply,
    S.state.res_twice hXW hWU x]

end AccessRank.General
