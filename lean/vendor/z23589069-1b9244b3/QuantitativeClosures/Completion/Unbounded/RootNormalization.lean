import QuantitativeClosures.Completion.Unbounded.RootCalculus
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rootDenominator (R : H →L[ℂ] H) : H →L[ℂ] H := R*R+(1-R)*(1-R)

/-- Uniform strictly positive denominator, including the zero Hilbert space. -/
theorem rootDenominator_lower (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    (1/2 : ℝ) • (1 : H →L[ℂ] H) ≤ rootDenominator R := by
  have hC : IsSelfAdjoint (1-R) := (IsSelfAdjoint.one (H →L[ℂ] H)).sub hR
  apply sub_nonneg.mp
  apply ContinuousLinearMap.nonneg_iff_isPositive _ |>.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  have hRR : IsSelfAdjoint (R*R) := by simpa only [pow_two] using hR.pow 2
  have hCC : IsSelfAdjoint ((1-R)*(1-R)) := by simpa only [pow_two] using hC.pow 2
  refine ⟨(hRR.add hCC).sub
      (.of_nonneg (smul_nonneg (by norm_num : (0:ℝ)≤1/2) zero_le_one)),?_⟩
  intro g
  have h1 := R.apply_norm_sq_eq_inner_adjoint_right g
  have h2 := (1-R).apply_norm_sq_eq_inner_adjoint_right g
  have hr : R.adjoint=R := hR.star_eq
  have hc : (1-R).adjoint=1-R := hC.star_eq
  rw [hr] at h1
  rw [hc] at h2
  have hsum : R g+(1-R) g=g := by simp
  have ht := norm_add_le (R g) ((1-R) g)
  rw [hsum] at ht
  have hn : ‖g‖^2≤2*(‖R g‖^2+‖(1-R) g‖^2) := by
    nlinarith [norm_nonneg g,norm_nonneg (R g),norm_nonneg ((1-R) g),
      sq_nonneg (‖R g‖-‖(1-R) g‖)]
  change 0≤RCLike.re (inner ℂ ((rootDenominator R-(1/2:ℝ) • 1) g) g)
  rw [inner_re_symm]
  change ‖R g‖^2=RCLike.re (inner ℂ g (R (R g))) at h1
  change ‖(1-R) g‖^2=RCLike.re (inner ℂ g ((1-R) ((1-R) g))) at h2
  have hs : RCLike.re (inner ℂ g ((1/2:ℝ) •g))=(1/2)*‖g‖^2 := by
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,RCLike.re_ofReal_mul,
      ← norm_sq_eq_re_inner]
  change 0≤RCLike.re (inner ℂ g (R (R g)+(1-R) ((1-R) g)-(1/2:ℝ) •g))
  rw [inner_sub_right,inner_add_right,map_sub,map_add,← h1,← h2,hs]
  linarith

theorem rootDenominator_nonneg (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    0≤rootDenominator R :=
  (smul_nonneg (by norm_num : (0:ℝ)≤1/2) (zero_le_one : (0:H →L[ℂ] H)≤1)).trans
    (rootDenominator_lower R hR)

theorem rootDenominator_unit (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    IsUnit (rootDenominator R) := by
  apply CStarAlgebra.isUnit_of_le ((1/2:ℝ) • (1:H →L[ℂ] H))
    (rootDenominator_lower R hR)
  cfc_tac

def rootNormalizer (R : H →L[ℂ] H) : H →L[ℂ] H :=
  rootDenominator R ^ (-(1/2) : ℝ)

theorem rootNormalizer_nonneg (R : H →L[ℂ] H) : 0≤rootNormalizer R := CFC.rpow_nonneg

theorem rootNormalizer_commute (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    Commute R (rootNormalizer R) := by
  have hc : Commute R (1-R) := (Commute.one_right R).sub_right (Commute.refl R)
  have hd : Commute R (rootDenominator R) :=
    ((Commute.refl R).mul_right (Commute.refl R)).add_right (hc.mul_right hc)
  unfold rootNormalizer
  rw [CFC.rpow_eq_cfc_real (rootDenominator_nonneg R hR)]
  exact (hd.symm.cfc_real _).symm

theorem rootNormalizer_inverse (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    rootDenominator R * (rootNormalizer R * rootNormalizer R)=1 ∧
      (rootNormalizer R * rootNormalizer R) * rootDenominator R=1 := by
  let D := rootDenominator R
  have hp : 0≤D := rootDenominator_nonneg R hR
  have hu : IsUnit D := rootDenominator_unit R hR
  have he : rootNormalizer R * rootNormalizer R=D ^ (-1:ℝ) := by
    unfold rootNormalizer
    rw [← CFC.rpow_add hu]
    norm_num
  rw [he]
  constructor
  · change D * D ^ (-1:ℝ)=1
    calc
      _ = D ^ (1:ℝ) * D ^ (-1:ℝ) := congrArg (fun X => X * D ^ (-1:ℝ)) (CFC.rpow_one D hp).symm
      _ = D ^ (1 + -1:ℝ) := (CFC.rpow_add hu).symm
      _ = 1 := by norm_num; exact CFC.rpow_zero D hp
  · change D ^ (-1:ℝ) * D=1
    calc
      _ = D ^ (-1:ℝ) * D ^ (1:ℝ) := congrArg (fun X => D ^ (-1:ℝ) * X) (CFC.rpow_one D hp).symm
      _ = D ^ (-1 + 1:ℝ) := (CFC.rpow_add hu).symm
      _ = 1 := by norm_num; exact CFC.rpow_zero D hp

theorem rootNormalizer_surjective (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    Function.Surjective (rootNormalizer R) := by
  intro g
  refine ⟨rootNormalizer R (rootDenominator R g),?_⟩
  have hh := congrArg (fun T : H →L[ℂ] H => T g) (rootNormalizer_inverse R hR).2
  exact hh

/-- Bounded positive-root uniqueness identifies BOTH normalized factors.
The inverse identity is proved above; only the preceding graph-derived B D=R²
identity is needed by this algebra lemma. -/
theorem normalized_competing_roots (R B : H →L[ℂ] H) (hpR : R.IsPositive)
    (hnR : ‖R‖≤1) (hBD : B * rootDenominator R=R*R) :
    boundedRoot B=R * rootNormalizer R ∧
      boundedComplementRoot B=(1-R)*rootNormalizer R := by
  let E := rootNormalizer R
  have hR := hpR.isSelfAdjoint
  have hc : Commute R E := rootNormalizer_commute R hR
  have hc' : Commute (1-R) E := (Commute.one_left E).sub_left hc
  have he : 0≤E := rootNormalizer_nonneg R
  have hr : 0≤R := (ContinuousLinearMap.nonneg_iff_isPositive R).mpr hpR
  have hr' : 0≤1-R := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg R hr).mp hnR)
  have hB : B=(R*R)*(E*E) := by
    have hh := congrArg (fun X : H →L[ℂ] H => X*(E*E)) hBD
    change (B*rootDenominator R)*(E*E)=(R*R)*(E*E) at hh
    rw [mul_assoc,(rootNormalizer_inverse R hR).1,mul_one] at hh
    exact hh
  have hsq : (R*E)*(R*E)=B := by
    rw [show (R*E)*(R*E)=(R*R)*(E*E) from by simpa only [pow_two] using hc.mul_pow 2]
    exact hB.symm
  have hsum : B+((1-R)*(1-R))*(E*E)=1 := by
    rw [hB,← add_mul]
    exact (rootNormalizer_inverse R hR).1
  have hsq' : ((1-R)*E)*((1-R)*E)=1-B := by
    rw [show ((1-R)*E)*((1-R)*E)=((1-R)*(1-R))*(E*E) from
      by simpa only [pow_two] using hc'.mul_pow 2]
    exact eq_sub_of_add_eq' hsum
  exact ⟨CFC.sqrt_unique hsq (hc.mul_nonneg hr he),
    CFC.sqrt_unique hsq' (hc'.mul_nonneg hr' he)⟩

end QuantitativeClosures.Completion.Unbounded
