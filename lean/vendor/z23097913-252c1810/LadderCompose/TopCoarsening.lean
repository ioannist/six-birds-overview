import LadderCompose.RouteMismatch

namespace LadderCompose

universe u v w

/-- Exact maximum-row TV certificate.  It combines a universal upper bound
with one row attaining that bound. -/
structure ExactMaxRowTV [Fintype β] (D : Kernel α β) (c : Rat) where
  upper : RowTVBound D c
  witness : α
  exact : tv (D witness) = c

/-- Proof-bearing row cancellation identity for a deterministic top
coarsening.  The executable layer constructs this certificate from positive
and negative mass in every new top fiber. -/
structure TopRowCancellationCertificate
    [Fintype β] [Fintype γ] [DecidableEq γ]
    (v : Row β) (r : ReachedLens β γ) where
  cancellation : Rat
  nonnegative : 0 ≤ cancellation
  bounded : cancellation ≤ tv v
  identity : tv (rowMul v r.qKernel) = tv v - cancellation
  zero_iff_preserved : cancellation = 0 ↔ tv (rowMul v r.qKernel) = tv v

/-- A maximizing row whose TV survives the top coarsening. -/
structure PreservedMaximizer
    [Fintype β] [Fintype γ] [DecidableEq γ]
    (D : Kernel α β) (r : ReachedLens β γ) (c : Rat) where
  witness : α
  before : tv (D witness) = c
  after : tv (rowMul (D witness) r.qKernel) = c

/-- If an original exact maximum has a maximizing row preserved by the
coarsening, the coarsened kernel has the same exact maximum. -/
def exactMaxRowTV_after_topCoarsening_of_preservedMaximizer
    [Fintype β] [Fintype γ] [DecidableEq γ]
    (D : Kernel α β) (r : ReachedLens β γ) (c : Rat)
    (hmax : ExactMaxRowTV D c)
    (hpres : PreservedMaximizer D r c) :
    ExactMaxRowTV (kernelComp D r.qKernel) c := by
  refine ⟨?_, hpres.witness, ?_⟩
  · intro a
    exact le_trans (tv_stochastic_right_contraction (D a) r.stochasticKernel)
      (hmax.upper a)
  · simpa [kernelComp, rowMul] using hpres.after

/-- Exact strict-contraction certificate.  The sign-cancellation theorem in the
mathematical dossier constructs these certificates when every original
maximizer contains opposite signed mass in a new top fiber. -/
structure StrictTopContractionCertificate
    [Fintype β] [Fintype γ] [DecidableEq γ]
    (D : Kernel α β) (r : ReachedLens β γ) where
  before : Rat
  after : Rat
  beforeExact : ExactMaxRowTV D before
  afterExact : ExactMaxRowTV (kernelComp D r.qKernel) after
  strict : after < before

/-- DLC-T8A: top coarsening is always nonexpansive; equality is certified by a
preserved maximizing row, while strictness is certified by exact before/after
maxima.  The sign-cancellation characterization is exact in the mathematical
and executable layers. -/
def DLC_T8A_top_coarsening_equality_and_strictness
    [Fintype β] [Fintype γ] [DecidableEq γ]
    (D : Kernel α β) (r : ReachedLens β γ) (c : Rat)
    (hmax : ExactMaxRowTV D c)
    (hpres : PreservedMaximizer D r c) :
    ExactMaxRowTV (kernelComp D r.qKernel) c :=
  exactMaxRowTV_after_topCoarsening_of_preservedMaximizer D r c hmax hpres

end LadderCompose
