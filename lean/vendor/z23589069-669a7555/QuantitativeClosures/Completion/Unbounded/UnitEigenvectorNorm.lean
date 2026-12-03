import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- An actual norm-one eigenvector supplies an exact lower idempotence norm bound. -/
theorem unit_eigenvector_idempotence_lower (T : H →L[ℝ] H) (f : H) (hf : ‖f‖=1)
    (r : ℝ) (he : T f=r • f) : |r*r-r|≤‖T*T-T‖ := by
  have hvalue : (T*T-T) f=(r*r-r) • f := by
    change T (T f)-T f=_
    rw [he,map_smul,he,smul_smul,sub_smul]
  have hh := (T*T-T).le_opNorm f
  rw [hvalue,norm_smul,hf,mul_one,mul_one,Real.norm_eq_abs] at hh
  exact hh
end QuantitativeClosures.Completion.Unbounded
