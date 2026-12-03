import QuantitativeClosures.Completion.Unbounded.RootCalculus
import Mathlib.Analysis.Normed.Ring.Units
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A genuine self-adjoint idempotent has only the actual scalar spectral points 0 and 1. -/
theorem projection_spectrum_binary (P : H →L[ℂ] H) (hP : IsSelfAdjoint P)
    (hi : IsIdempotentElem P) (x : ℝ) (hx : x∈spectrum ℝ P) : x=0 ∨ x=1 := by
  have he : cfc (fun x : ℝ => x*x-x) P=cfc (0:ℝ → ℝ) P := by
    rw [cfc_sub (fun y : ℝ => y*y) (fun y : ℝ => y) P (by fun_prop) continuousOn_id,
      cfc_mul (fun y : ℝ => y) (fun y : ℝ => y) P continuousOn_id continuousOn_id,
      cfc_id' ℝ P hP,cfc_zero ℝ P]
    exact sub_eq_zero.mpr hi
  have hx' := eqOn_of_cfc_eq_cfc he (by fun_prop) continuousOn_const hP hx
  change x*x-x=0 at hx'
  have hp : x*(x-1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Actual CFC inverse of P-xI with the SHARP orthogonal-sector norm bound. -/
theorem projection_shift_inverse (P : H →L[ℂ] H) (hP : IsSelfAdjoint P)
    (hi : IsIdempotentElem P) (x : ℝ) (hx0 : 0<x) (hx1 : x<1) :
    ∃ R : H →L[ℂ] H,
      (P-x • (1:H →L[ℂ] H))*R=1 ∧ R*(P-x • (1:H →L[ℂ] H))=1 ∧
      ‖R‖≤ max (1/(1-x)) (1/x) := by
  have hnon : ∀ y∈spectrum ℝ P, y-x≠0 := by
    intro y hy
    rcases projection_spectrum_binary P hP hi y hy with rfl | rfl <;> linarith
  have hcont : ContinuousOn (fun y : ℝ => (y-x)⁻¹) (spectrum ℝ P) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hnon
  let R := cfc (fun y : ℝ => (y-x)⁻¹) P
  have heA : cfc (fun y : ℝ => y-x) P=P-x • (1:H →L[ℂ] H) := by
    rw [cfc_sub (fun y : ℝ => y) (fun _ : ℝ => x) P continuousOn_id continuousOn_const,
      cfc_id' ℝ P hP,cfc_const x P hP,Algebra.algebraMap_eq_smul_one]
  have he1 : (P-x • (1:H →L[ℂ] H))*R=1 := by
    rw [← heA,← cfc_mul _ _ P (by fun_prop) hcont]
    calc
      cfc (fun y : ℝ => (y-x)*(y-x)⁻¹) P = cfc (1:ℝ → ℝ) P :=
        cfc_congr (fun y hy => mul_inv_cancel₀ (hnon y hy))
      _ = 1 := cfc_one ℝ P hP
  have he2 : R*(P-x • (1:H →L[ℂ] H))=1 := by
    rw [← heA,← cfc_mul _ _ P hcont (by fun_prop)]
    calc
      cfc (fun y : ℝ => (y-x)⁻¹*(y-x)) P = cfc (1:ℝ → ℝ) P :=
        cfc_congr (fun y hy => inv_mul_cancel₀ (hnon y hy))
      _ = 1 := cfc_one ℝ P hP
  refine ⟨R,he1,he2,?_⟩
  apply norm_cfc_le (le_trans (div_nonneg zero_le_one (by linarith : 0≤1-x)) (le_max_left _ _))
  intro y hy
  rcases projection_spectrum_binary P hP hi y hy with rfl | rfl
  · simp only [zero_sub,norm_inv,norm_neg,Real.norm_eq_abs,abs_of_pos hx0]
    simpa only [one_div] using (le_max_right (1/(1-x)) (1/x))
  · rw [norm_inv,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-x)]
    simpa only [one_div] using (le_max_left (1/(1-x)) (1/x))

/-- Actual Neumann spectral exclusion; there is NO commutation premise for T and P. -/
theorem near_projection_spectral_exclusion (T P : H →L[ℂ] H) (hP : IsSelfAdjoint P)
    (hi : IsIdempotentElem P) (eta : ℝ) (heta : 0≤eta) (hc : ‖T-P‖≤eta)
    (x : ℝ) (hx0 : eta<x) (hx1 : x<1-eta) : x∉spectrum ℝ T := by
  have hxpos : 0<x := lt_of_le_of_lt heta hx0
  have hxlt : x<1 := by linarith
  obtain ⟨R,hAR,hRA,hnR⟩ := projection_shift_inverse P hP hi x hxpos hxlt
  have hnorm : ‖R*(T-P)‖<1 := by
    have hm := norm_mul_le R (T-P)
    have hu : ‖R*(T-P)‖≤ max (1/(1-x)) (1/x)*eta := hm.trans
      (mul_le_mul hnR hc (norm_nonneg _) (by positivity))
    have h1 : (1/(1-x))*eta<1 := by
      rw [one_div,inv_mul_eq_div,div_lt_one (by linarith : 0<1-x)]
      linarith
    have h2 : (1/x)*eta<1 := by
      rw [one_div,inv_mul_eq_div,div_lt_one hxpos]
      exact hx0
    have he : max (1/(1-x)) (1/x)*eta=max ((1/(1-x))*eta) ((1/x)*eta) :=
      max_mul_of_nonneg _ _ heta
    rw [he] at hu
    exact hu.trans_lt (max_lt h1 h2)
  have hu1 : IsUnit (P-x • (1:H →L[ℂ] H)) := isUnit_iff_exists.mpr ⟨R,hAR,hRA⟩
  have hu2 : IsUnit (1+R*(T-P)) := by
    have hh := (Units.oneSub (-(R*(T-P))) (by rwa [norm_neg])).isUnit
    simpa only [Units.val_oneSub,sub_neg_eq_add] using hh
  have he : (P-x • (1:H →L[ℂ] H))*(1+R*(T-P))=T-x • (1:H →L[ℂ] H) := by
    rw [mul_add,mul_one,← mul_assoc,hAR,one_mul]
    abel
  have hu : IsUnit (T-x • (1:H →L[ℂ] H)) := he ▸ hu1.mul hu2
  rw [spectrum.mem_iff,not_not,Algebra.algebraMap_eq_smul_one]
  simpa only [neg_sub] using hu.neg
end QuantitativeClosures.Completion.Unbounded
