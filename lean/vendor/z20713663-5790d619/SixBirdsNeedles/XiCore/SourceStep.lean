import SixBirdsNeedles.XiCore.HilbertKernelXi

/-! A source step for the fixed Hilbert XI audit. The balance is an exact
operation identity, independent of any strong closure estimate. -/

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore

variable (E F : Type*)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A state returned from an actual linear transport and a declared source.
The native probe is fixed across this step. -/
structure XiSourceStep where
  native : E →L[ℝ] F
  transport : E →L[ℝ] E
  before : E
  after : E
  source : E
  balance : after = transport before + source

namespace XiSourceStep

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact XI return of an actual source step. The source remains visible;
this theorem does not bound it by native currency. -/
theorem xi_return (S : XiSourceStep E F) :
    hilbertKernelXi S.native S.after =
      hilbertKernelXi S.native (S.transport S.before) +
        hilbertKernelXi S.native S.source := by
  rw [S.balance, map_add]

/-- The source-free step has an exact XI transport identity. -/
theorem xi_return_source_zero (S : XiSourceStep E F)
    (hsource : S.source = 0) :
    hilbertKernelXi S.native S.after =
      hilbertKernelXi S.native (S.transport S.before) := by
  rw [S.xi_return, hsource, map_zero, add_zero]

/-- If an actual source step returns to the same state, every strict
transport reduction of its XI residual must be replenished by the source.
The inequality itself does not assume a strict factor. -/
theorem xi_source_lower_bound_of_fixed_point (S : XiSourceStep E F)
    (hfixed : S.after = S.before) (a : ℝ)
    (htransport :
      ‖hilbertKernelXi S.native (S.transport S.before)‖ ≤
        a * ‖hilbertKernelXi S.native S.before‖) :
    (1 - a) * ‖hilbertKernelXi S.native S.before‖ ≤
      ‖hilbertKernelXi S.native S.source‖ := by
  have htri :
      ‖hilbertKernelXi S.native S.before‖ ≤
        ‖hilbertKernelXi S.native (S.transport S.before)‖ +
          ‖hilbertKernelXi S.native S.source‖ := by
    calc
      ‖hilbertKernelXi S.native S.before‖ =
          ‖hilbertKernelXi S.native S.after‖ := by rw [hfixed]
      _ = ‖hilbertKernelXi S.native (S.transport S.before) +
          hilbertKernelXi S.native S.source‖ := by rw [S.xi_return]
      _ ≤ _ := norm_add_le _ _
  nlinarith

/-- A source-free fixed point can satisfy a strict XI transport gain only
when its XI residual is zero. -/
theorem xi_fixed_point_zero_of_strict_transport_source_zero
    (S : XiSourceStep E F) (hfixed : S.after = S.before)
    (hsource : S.source = 0) (a : ℝ) (ha : a < 1)
    (htransport :
      ‖hilbertKernelXi S.native (S.transport S.before)‖ ≤
        a * ‖hilbertKernelXi S.native S.before‖) :
    hilbertKernelXi S.native S.before = 0 := by
  have h := S.xi_source_lower_bound_of_fixed_point hfixed a htransport
  rw [hsource, map_zero, norm_zero] at h
  have hnorm : ‖hilbertKernelXi S.native S.before‖ = 0 := by
    nlinarith [norm_nonneg (hilbertKernelXi S.native S.before)]
  exact norm_eq_zero.mp hnorm

end XiSourceStep

#print axioms XiSourceStep.xi_return
#print axioms XiSourceStep.xi_return_source_zero
#print axioms XiSourceStep.xi_source_lower_bound_of_fixed_point
#print axioms XiSourceStep.xi_fixed_point_zero_of_strict_transport_source_zero

end SixBirdsNeedles.XiCore
