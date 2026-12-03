import ToleranceDescent.RelationalDescent
import QuotientAtlas.Tolerance.ExactRecovery

/-! Source ownership: Paper 1 owns reached exact factorization/uniqueness;
Paper 3 owns the tolerance kernel boundary. This module adds center gates. -/
namespace ToleranceDescent
variable {X Q R : Type}

/-- Exact recovery retains the allowed-value condition. -/
theorem equality_descent_iff_exact_and_allowed (P : FiniteCenterPackage X Q R) :
    Nonempty (ApproximateFactor P Eq) ↔
    LessMore.FactorsThrough P.q P.h ∧ AllOutputsAllowed P := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f.value, f.respects⟩, ?_⟩
    intro x
    have ha := f.allowed (reachedMap P.q x)
    rw [f.respects x] at ha
    exact ha
  · rintro ⟨⟨phi, hp⟩, ha⟩
    refine ⟨⟨phi, ?_, hp⟩⟩
    intro c
    rcases reached_surjective P.q c with ⟨x, hx⟩
    have hpx : phi (reachedMap P.q x) = P.h x := hp x
    rw [← hx, hpx]
    exact ha x

/-- Direct Paper-1 statement, now with the exact necessary center gate. -/
theorem equality_descent_iff_fiberConstant_and_allowed
    (P : FiniteCenterPackage X Q R) :
    Nonempty (ApproximateFactor P Eq) ↔
    LessMore.FiberConstant P.q P.h ∧ AllOutputsAllowed P := by
  rw [equality_descent_iff_exact_and_allowed]
  exact and_congr (LessMore.fiberConstant_iff_factorsThrough P.q P.h).symm Iff.rfl

theorem TDR_T1_equality_recovery (P : FiniteCenterPackage X Q R)
    (ha : AllOutputsAllowed P) :
    Nonempty (ApproximateFactor P Eq) ↔ LessMore.FactorsThrough P.q P.h := by
  rw [equality_descent_iff_exact_and_allowed]
  exact ⟨And.left, fun h => ⟨h, ha⟩⟩

/-- Exact factors are unique as reached maps; this supplies no general unique
center theorem for a nontransitive tolerance. -/
theorem equality_factor_unique (P : FiniteCenterPackage X Q R)
    (f g : ApproximateFactor P Eq) : f = g := by
  apply approximateFactor_ext P Eq f g
  exact LessMore.factor_unique_on_image P.q P.h f.value g.value f.respects g.respects

/-- Reuse, not a new kernel-characterization claim. -/
theorem paper3_kernel_boundary (rho : Tolerance R) :
    QuotientAtlas.Tolerance.KernelRealizable rho ↔
      QuotientAtlas.Tolerance.IsTransitive rho :=
  QuotientAtlas.Tolerance.kernelRealizable_iff_transitive rho

/-- Useful source-owned equivalence completion boundary. -/
theorem paper3_path_repair (rho : Tolerance R) (a b : R) :
    (QuotientAtlas.Tolerance.ExactRepair rho).r a b ↔
      QuotientAtlas.Tolerance.Path rho a b :=
  QuotientAtlas.Tolerance.exactRepair_iff_path rho a b

end ToleranceDescent
