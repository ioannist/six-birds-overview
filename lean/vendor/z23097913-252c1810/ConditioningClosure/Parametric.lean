import ConditioningClosure.ApproxObjectFiltration

namespace ConditioningClosure

open LadderCompose

universe u

variable {α : Type u} [Fintype α]

/-- Proof-carrying fixed-carrier kernel perturbation. -/
structure KernelPerturbation where
  before : StochasticKernel α α
  after : StochasticKernel α α
  radius : Rat
  nonnegative : 0 ≤ radius
  bounded : StochasticKernelDistanceBound before after radius
  perturbationClass : PerturbationClass

namespace KernelPerturbation

/-- Reversal of a fixed-carrier perturbation. -/
def reverse (P : KernelPerturbation (α := α)) :
    KernelPerturbation (α := α) where
  before := P.after
  after := P.before
  radius := P.radius
  nonnegative := P.nonnegative
  bounded := kernelDistanceBound_symm P.before.val P.after.val P.radius P.bounded
  perturbationClass := P.perturbationClass

/-- Every perturbation acts by at most its radius on every source probability
row. -/
theorem actionDistanceBound (P : KernelPerturbation (α := α))
    (μ : ProbabilityRow α) :
    rowDistance (rowMul μ.val P.before.val) (rowMul μ.val P.after.val) ≤
      P.radius :=
  rowDistance_rowMul_le_stochasticKernelDistanceBound
    μ P.before P.after P.radius P.bounded

/-- Residual movement in absolute value. -/
theorem residualDifferenceBound (P : KernelPerturbation (α := α))
    (μ : ProbabilityRow α) :
    |residual μ P.before - residual μ P.after| ≤ P.radius :=
  residual_difference_abs_le P.before P.after μ P.radius P.nonnegative P.bounded

/-- The perturbation's packaged filtration interleaving. -/
def filtrationInterleaving (P : KernelPerturbation (α := α)) :
    ApproxObjectFiltrationInterleaving P.before P.after P.radius :=
  filtrationInterleavingCertificate P.before P.after P.radius P.bounded

end KernelPerturbation

/-- An exact source fixed point becomes a radius-approximate target fixed point. -/
theorem exactFixed_becomes_approxFixed
    (P : KernelPerturbation (α := α)) (π : ProbabilityRow α)
    (hπ : ExactFixed P.before π) : ApproxFixed P.after π P.radius := by
  have hzero : ApproxFixed P.before π 0 := by
    exact approxFixed_of_exactFixed P.before π 0 (by decide) hπ
  have h := P.filtrationInterleaving.forward π 0 hzero
  simpa using h

/-- CC-T4A: approximate objects of the source package are controlled around an
exact fixed point of a contractive target package.  This is the denominator-
free form of `TV(μ,π_F) ≤ (η+κ)/(1-c_F)`. -/
theorem approxFixed_distance_to_perturbed_fixed_scaled
    (P : KernelPerturbation (α := α))
    (C : ContractiveCompletion P.after)
    (μ πF : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed P.before μ η)
    (hπF : ExactFixed P.after πF) :
    (1 - C.coefficient) * rowDistance μ.val πF.val ≤ η + P.radius := by
  have htransport : ApproxFixed P.after μ (η + P.radius) :=
    P.filtrationInterleaving.forward μ η hμ
  exact le_trans (approxFixed_distance_to_fixed_scaled P.after C μ πF hπF)
    htransport

/-- CC-T4B: oriented fixed-point displacement.  The source completion need not
be contractive; only the target requires a contraction certificate. -/
theorem fixedPoint_displacement_scaled
    (P : KernelPerturbation (α := α))
    (C : ContractiveCompletion P.after)
    (πE πF : ProbabilityRow α)
    (hπE : ExactFixed P.before πE)
    (hπF : ExactFixed P.after πF) :
    (1 - C.coefficient) * rowDistance πE.val πF.val ≤ P.radius := by
  have h := approxFixed_distance_to_perturbed_fixed_scaled
    P C πE πF 0 (by
      exact approxFixed_of_exactFixed P.before πE 0 (by decide) hπE) hπF
  simpa using h

/-- Catalog form of the oriented fixed-point displacement estimate. -/
theorem fixedPoint_displacement_div_gap
    (P : KernelPerturbation (α := α))
    (C : ContractiveCompletion P.after)
    (πE πF : ProbabilityRow α)
    (hπE : ExactFixed P.before πE)
    (hπF : ExactFixed P.after πF) :
    rowDistance πE.val πF.val ≤
      P.radius / (1 - C.coefficient) := by
  apply (le_div_iff₀ (contractive_gap_positive P.after C)).2
  simpa [mul_comm] using
    fixedPoint_displacement_scaled P C πE πF hπE hπF

/-- When both endpoints are contractive, both oriented condition-number bounds
are available. -/
theorem fixedPoint_displacement_two_sided_scaled
    (P : KernelPerturbation (α := α))
    (CE : ContractiveCompletion P.before)
    (CF : ContractiveCompletion P.after)
    (πE πF : ProbabilityRow α)
    (hπE : ExactFixed P.before πE)
    (hπF : ExactFixed P.after πF) :
    ((1 - CF.coefficient) * rowDistance πE.val πF.val ≤ P.radius) ∧
    ((1 - CE.coefficient) * rowDistance πE.val πF.val ≤ P.radius) := by
  constructor
  · exact fixedPoint_displacement_scaled P CF πE πF hπE hπF
  · have h := fixedPoint_displacement_scaled P.reverse CE πF πE hπF hπE
    rw [rowDistance_symm πF.val πE.val] at h
    exact h

/-- Both exact quotient orientations when both endpoints are contractive. -/
theorem fixedPoint_displacement_two_sided_div_gap
    (P : KernelPerturbation (α := α))
    (CE : ContractiveCompletion P.before)
    (CF : ContractiveCompletion P.after)
    (πE πF : ProbabilityRow α)
    (hπE : ExactFixed P.before πE)
    (hπF : ExactFixed P.after πF) :
    (rowDistance πE.val πF.val ≤
      P.radius / (1 - CF.coefficient)) ∧
    (rowDistance πE.val πF.val ≤
      P.radius / (1 - CE.coefficient)) := by
  constructor
  · exact fixedPoint_displacement_div_gap P CF πE πF hπE hπF
  · have h := fixedPoint_displacement_div_gap P.reverse CE πF πE hπF hπE
    rwa [rowDistance_symm πF.val πE.val] at h

/-- Catalog quotient form for a source approximate fixed point measured from
the exact target fixed point. -/
theorem approxFixed_distance_to_perturbed_fixed_div_gap
    (P : KernelPerturbation (α := α))
    (C : ContractiveCompletion P.after)
    (μ πF : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed P.before μ η)
    (hπF : ExactFixed P.after πF) :
    rowDistance μ.val πF.val ≤
      (η + P.radius) / (1 - C.coefficient) := by
  apply (le_div_iff₀ (contractive_gap_positive P.after C)).2
  simpa [mul_comm] using
    approxFixed_distance_to_perturbed_fixed_scaled P C μ πF η hμ hπF

/-- An exact row-diameter coefficient can move by at most twice the maximum-row
kernel radius, in the first orientation. -/
theorem exactCoefficient_le_add_two_radius
    (E F : StochasticKernel α α) (cE cF κ : Rat)
    (eCert : ExactContractionCoefficient E cE)
    (fBound : ContractionCoefficientBound F cF)
    (hEF : StochasticKernelDistanceBound E F κ) :
    cE ≤ cF + (κ + κ) := by
  rw [← eCert.attains]
  calc
    rowDistance (E.val eCert.left) (E.val eCert.right)
        ≤ rowDistance (E.val eCert.left) (F.val eCert.left) +
          rowDistance (F.val eCert.left) (E.val eCert.right) :=
      rowDistance_triangle _ _ _
    _ ≤ rowDistance (E.val eCert.left) (F.val eCert.left) +
          (rowDistance (F.val eCert.left) (F.val eCert.right) +
           rowDistance (F.val eCert.right) (E.val eCert.right)) := by
      have htri := rowDistance_triangle
        (F.val eCert.left) (F.val eCert.right) (E.val eCert.right)
      gcongr
    _ ≤ κ + (cF + κ) := by
      apply add_le_add
      · exact hEF eCert.left
      · apply add_le_add
        · exact fBound eCert.left eCert.right
        · rw [rowDistance_symm]
          exact hEF eCert.right
    _ = cF + (κ + κ) := by
      ring

/-- CC-T4C: exact Dobrushin row coefficients are 2-Lipschitz in maximum-row
TV.  The conjunction is equivalent to `|cE-cF| ≤ 2κ`. -/
theorem contractionCoefficient_two_sided_lipschitz
    (E F : StochasticKernel α α) (cE cF κ : Rat)
    (eCert : ExactContractionCoefficient E cE)
    (fCert : ExactContractionCoefficient F cF)
    (hEF : StochasticKernelDistanceBound E F κ) :
    cE ≤ cF + (κ + κ) ∧ cF ≤ cE + (κ + κ) := by
  constructor
  · exact exactCoefficient_le_add_two_radius E F cE cF κ
      eCert fCert.upper hEF
  · exact exactCoefficient_le_add_two_radius F E cF cE κ
      fCert eCert.upper (kernelDistanceBound_symm E.val F.val κ hEF)

/-- Independent public CC-T4 target-oriented displacement. No contraction
certificate for the source kernel is required. -/
theorem CC_T4_oriented_fixed_point_displacement
    (P : KernelPerturbation (α := α))
    (targetContractive : ContractiveCompletion P.after)
    (πE πF : ProbabilityRow α)
    (hπE : ExactFixed P.before πE)
    (hπF : ExactFixed P.after πF) :
    rowDistance πE.val πF.val ≤
      P.radius / (1 - targetContractive.coefficient) :=
  fixedPoint_displacement_div_gap P targetContractive πE πF hπE hπF

/-- Independent public CC-T4 approximate-source branch, again oriented only
toward the contractive target. -/
theorem CC_T4_oriented_approximate_fixed_displacement
    (P : KernelPerturbation (α := α))
    (targetContractive : ContractiveCompletion P.after)
    (μ πF : ProbabilityRow α) (η : Rat)
    (hμ : ApproxFixed P.before μ η)
    (hπF : ExactFixed P.after πF) :
    rowDistance μ.val πF.val ≤
      (η + P.radius) / (1 - targetContractive.coefficient) :=
  approxFixed_distance_to_perturbed_fixed_div_gap
    P targetContractive μ πF η hμ hπF

/-- Independent public CC-T4 coefficient branch; exact row-diameter
certificates suffice and neither kernel must be contractive. -/
theorem CC_T4_contraction_coefficient_two_lipschitz
    (E F : StochasticKernel α α) (cE cF κ : Rat)
    (eCert : ExactContractionCoefficient E cE)
    (fCert : ExactContractionCoefficient F cF)
    (hEF : StochasticKernelDistanceBound E F κ) :
    cE ≤ cF + (κ + κ) ∧ cF ≤ cE + (κ + κ) :=
  contractionCoefficient_two_sided_lipschitz E F cE cF κ eCert fCert hEF

/-- Public CC-T4 release theorem collecting both oriented displacement
quotients, the approximate-target quotient, and the sharp `2κ` coefficient
movement in both directions. -/
theorem CC_T4_fixed_point_displacement_and_condition_number
    (P : KernelPerturbation (α := α))
    (CE : ContractiveCompletion P.before)
    (CF : ContractiveCompletion P.after)
    (πE πF μ : ProbabilityRow α) (η cE cF : Rat)
    (hπE : ExactFixed P.before πE)
    (hπF : ExactFixed P.after πF)
    (hμ : ApproxFixed P.before μ η)
    (eCert : ExactContractionCoefficient P.before cE)
    (fCert : ExactContractionCoefficient P.after cF) :
    ((rowDistance πE.val πF.val ≤
        P.radius / (1 - CF.coefficient)) ∧
     (rowDistance πE.val πF.val ≤
        P.radius / (1 - CE.coefficient))) ∧
    (rowDistance μ.val πF.val ≤
      (η + P.radius) / (1 - CF.coefficient)) ∧
    (cE ≤ cF + (P.radius + P.radius) ∧
     cF ≤ cE + (P.radius + P.radius)) := by
  exact ⟨fixedPoint_displacement_two_sided_div_gap P CE CF πE πF hπE hπF,
    approxFixed_distance_to_perturbed_fixed_div_gap P CF μ πF η hμ hπF,
    contractionCoefficient_two_sided_lipschitz
      P.before P.after cE cF P.radius eCert fCert P.bounded⟩

end ConditioningClosure
