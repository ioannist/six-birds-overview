import ConditioningClosure.Contraction

namespace ConditioningClosure

open LadderCompose

universe u

variable {α : Type u} [Fintype α]

/-- The approximate-object set at tolerance `η`. -/
def ApproxObjectSet (E : StochasticKernel α α) (η : Rat) :=
  { μ : ProbabilityRow α // ApproxFixed E μ η }

/-- Pointwise predicate form of the approximate-object filtration. -/
def InApproxObjectSet (E : StochasticKernel α α) (η : Rat)
    (μ : ProbabilityRow α) : Prop := ApproxFixed E μ η

/-- Approximate-object membership is monotone in the residual tolerance. -/
theorem approxObjectSet_monotone_tolerance
    (E : StochasticKernel α α) (μ : ProbabilityRow α)
    {η η' : Rat} (hη : η ≤ η')
    (h : InApproxObjectSet E η μ) : InApproxObjectSet E η' μ :=
  le_trans h hη

/-- One-sided reverse-triangle estimate for fixed-point residuals. -/
theorem residual_le_residual_add_actionDistance
    (E F : StochasticKernel α α) (μ : ProbabilityRow α) :
    residual μ F ≤ residual μ E +
      rowDistance (rowMul μ.val E.val) (rowMul μ.val F.val) := by
  exact rowDistance_triangle _ _ _

/-- Kernel motion by radius `κ` moves every residual by at most `κ`, in the
forward one-sided form. -/
theorem residual_after_le_before_add_radius
    (E F : StochasticKernel α α) (μ : ProbabilityRow α) (κ : Rat)
    (h : StochasticKernelDistanceBound E F κ) :
    residual μ F ≤ residual μ E + κ := by
  calc
    residual μ F ≤ residual μ E +
        rowDistance (rowMul μ.val E.val) (rowMul μ.val F.val) :=
      residual_le_residual_add_actionDistance E F μ
    _ ≤ residual μ E + κ := by
      gcongr
      exact rowDistance_rowMul_le_stochasticKernelDistanceBound μ E F κ h

/-- Symmetric pair of residual inequalities.  Over rationals this is exactly
`|r_E(μ)-r_F(μ)| ≤ κ`, but the pair form is easier to reuse without additional
ordered-ring automation. -/
theorem residual_difference_two_sided
    (E F : StochasticKernel α α) (μ : ProbabilityRow α) (κ : Rat)
    (h : StochasticKernelDistanceBound E F κ) :
    residual μ E ≤ residual μ F + κ ∧
    residual μ F ≤ residual μ E + κ := by
  constructor
  · exact residual_after_le_before_add_radius F E μ κ
      (kernelDistanceBound_symm E.val F.val κ h)
  · exact residual_after_le_before_add_radius E F μ κ h

/-- Absolute-value presentation of the residual perturbation theorem. -/
theorem residual_difference_abs_le
    (E F : StochasticKernel α α) (μ : ProbabilityRow α) (κ : Rat)
    (_hκ : 0 ≤ κ)
    (h : StochasticKernelDistanceBound E F κ) :
    |residual μ E - residual μ F| ≤ κ := by
  have htwo := residual_difference_two_sided E F μ κ h
  apply (abs_le).2
  constructor
  · have hsub : residual μ F - κ ≤ residual μ E :=
      (sub_le_iff_le_add).2 htwo.2
    exact (le_sub_iff_add_le).2 (by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub)
  · exact (sub_le_iff_le_add).2 (by
      simpa [add_comm] using htwo.1)

/-- Forward transport of approximate objects. No contraction hypothesis is
used: only the maximum-row perturbation radius. -/
theorem approxFixed_transport_forward
    (E F : StochasticKernel α α) (μ : ProbabilityRow α)
    (η κ : Rat) (hEF : StochasticKernelDistanceBound E F κ)
    (hμ : ApproxFixed E μ η) : ApproxFixed F μ (η + κ) := by
  calc
    residual μ F ≤ residual μ E + κ :=
      residual_after_le_before_add_radius E F μ κ hEF
    _ ≤ η + κ := by
      simpa [add_comm] using add_le_add_right hμ κ

/-- Backward transport through the same symmetric kernel metric. -/
theorem approxFixed_transport_backward
    (E F : StochasticKernel α α) (μ : ProbabilityRow α)
    (η κ : Rat) (hEF : StochasticKernelDistanceBound E F κ)
    (hμ : ApproxFixed F μ η) : ApproxFixed E μ (η + κ) := by
  exact approxFixed_transport_forward F E μ η κ
    (kernelDistanceBound_symm E.val F.val κ hEF) hμ

/-- Proof-carrying additive interleaving of the two approximate-object
filtrations. -/
structure ApproxObjectFiltrationInterleaving
    (E F : StochasticKernel α α) (κ : Rat) where
  forward : ∀ μ η, ApproxFixed E μ η → ApproxFixed F μ (η + κ)
  backward : ∀ μ η, ApproxFixed F μ η → ApproxFixed E μ (η + κ)

/-- CC-T3: maximum-row kernel distance gives a symmetric additive
interleaving of residual sublevel sets, with no contraction assumption. -/
def filtrationInterleavingCertificate
    (E F : StochasticKernel α α) (κ : Rat)
    (hEF : StochasticKernelDistanceBound E F κ) :
    ApproxObjectFiltrationInterleaving E F κ where
  forward := fun μ η hμ => approxFixed_transport_forward E F μ η κ hEF hμ
  backward := fun μ η hμ => approxFixed_transport_backward E F μ η κ hEF hμ

/-- CC-T3: the two substantive inclusions underlying the packaged
interleaving.  The accompanying certificate is data; this theorem is the
kernel-checked proposition advertised by the catalog. -/
theorem CC_T3_parametric_interleaving
    (E F : StochasticKernel α α) (κ : Rat)
    (hEF : StochasticKernelDistanceBound E F κ) :
    (∀ μ η, ApproxFixed E μ η → ApproxFixed F μ (η + κ)) ∧
    (∀ μ η, ApproxFixed F μ η → ApproxFixed E μ (η + κ)) := by
  exact ⟨fun μ η hμ => approxFixed_transport_forward E F μ η κ hEF hμ,
    fun μ η hμ => approxFixed_transport_backward E F μ η κ hEF hμ⟩

end ConditioningClosure
