import LadderCompose.PackInstantiation

namespace LadderCompose

universe u v w

/-- Pointwise kernel addition, used for the exact package-defect decomposition. -/
def addKernel (K L : Kernel α β) : Kernel α β := fun a b => K a b + L a b

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- Direct route reconstructed with an independently selected top lift. -/
def directPackageRoute
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (UhDir : BlockLift Z Y T.composite) : Kernel Z Z :=
  kernelComp (T.directRoute A B) UhDir.weight

/-- Staged route reconstructed with the canonical composite top lift. -/
def sequentialPackageRoute
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) : Kernel Z Z :=
  kernelComp (T.sequentialRoute A B Uf) (BlockLift.comp T Uf Ug).weight

/-- Full staged-minus-direct reconstructed-package difference. -/
def packageRouteDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite) : Kernel Z Z :=
  subKernel (T.sequentialPackageRoute A B Uf Ug)
    (T.directPackageRoute A B UhDir)

/-- Readout route defect reconstructed through the sequential composite lift. -/
def packageReadoutTerm
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) : Kernel Z Z :=
  kernelComp (T.routeDifference A B Uf) (BlockLift.comp T Uf Ug).weight

/-- Difference caused solely by selecting a direct top lift different from the
canonical sequential composite lift. -/
def packageLiftTerm
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite) : Kernel Z Z :=
  kernelComp (T.directRoute A B)
    (subKernel (BlockLift.comp T Uf Ug).weight UhDir.weight)

/-- Exact algebraic decomposition of the reconstructed-package defect into a
readout term and a final-lift term. -/
theorem packageRouteDifference_decomposition
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite) :
    T.packageRouteDifference A B Uf Ug UhDir =
      addKernel (T.packageReadoutTerm A B Uf Ug)
        (T.packageLiftTerm A B Uf Ug UhDir) := by
  classical
  funext z w
  simp [packageRouteDifference, sequentialPackageRoute, directPackageRoute,
    packageReadoutTerm, packageLiftTerm, routeDifference, addKernel,
    subKernel, kernelComp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_sub, sub_mul]


/-- Pushing a reconstructed-package defect through the common top readout
recovers the readout route defect, even when the final lifts differ. -/
theorem packageRouteDifference_pushforward
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite) :
    kernelComp (T.packageRouteDifference A B Uf Ug UhDir)
      T.composite.qKernel = T.routeDifference A B Uf := by
  classical
  unfold packageRouteDifference sequentialPackageRoute directPackageRoute
  rw [kernelComp_left_sub]
  simp [routeDifference, kernelComp_assoc,
    (BlockLift.comp T Uf Ug).section, UhDir.section]
  rw [← kernelComp_assoc Ug.weight Uf.weight T.composite.qKernel]
  have hs : kernelComp (kernelComp Ug.weight Uf.weight) T.composite.qKernel = identityKernel :=
    (BlockLift.comp T Uf Ug).section
  rw [hs, kernelComp_identity]

/-- Full package mismatch is never smaller than the readout mismatch: the
latter is a stochastic image of the former. -/
theorem routeMismatchBound_of_packageBound
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (c : Rat)
    (hPkg : RowTVBound (T.packageRouteDifference A B Uf Ug UhDir) c) :
    T.RouteMismatchBound A B Uf c := by
  intro z
  have hcontract := tv_stochastic_right_contraction
    ((T.packageRouteDifference A B Uf Ug UhDir) z)
    T.composite.stochasticKernel
  have hpushed :
      tv ((kernelComp (T.packageRouteDifference A B Uf Ug UhDir)
        T.composite.qKernel) z) ≤
      tv ((T.packageRouteDifference A B Uf Ug UhDir) z) := by
    simpa [kernelComp, rowMul] using hcontract
  rw [T.packageRouteDifference_pushforward A B Uf Ug UhDir] at hpushed
  exact le_trans hpushed (hPkg z)

/-- The lower half of the exact package-mismatch sandwich. -/
theorem DLC_T9_readout_is_lower_bound_for_package_mismatch
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (c : Rat) :
    RowTVBound (T.packageRouteDifference A B Uf Ug UhDir) c →
      T.RouteMismatchBound A B Uf c :=
  T.routeMismatchBound_of_packageBound A B Uf Ug UhDir c

/-- Rowwise lift-coherence bound.  The mathematical scalar `LC_h` is the least
such finite bound, computed by exact finite maximization in the executable
layer. -/
def LiftCoherenceBound
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (c : Rat) : Prop :=
  ∀ y, tv (subRow ((BlockLift.comp T Uf Ug).weight y) (UhDir.weight y)) ≤ c

/-- Proof-bearing finite-mixture step: the direct top readout exposes at most
`c` TV of final-lift incoherence.  The paper proves that every finite
stochastic direct readout admits this certificate whenever `LiftCoherenceBound`
holds; the structure keeps the proof interface small. -/
structure LiftExposureCertificate
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (c : Rat) where
  coherence : T.LiftCoherenceBound Uf Ug UhDir c
  exposure : RowTVBound (T.packageLiftTerm A B Uf Ug UhDir) c

/-- The readout term has exactly the same row TV as the original readout route
mismatch because the canonical composite lift is block-supported. -/
theorem packageReadoutTerm_rowTV
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (z : Z) :
    tv ((T.packageReadoutTerm A B Uf Ug) z) =
      tv ((T.routeDifference A B Uf) z) := by
  change tv (BlockLift.reconstruct (BlockLift.comp T Uf Ug)
      ((T.routeDifference A B Uf) z)) = tv ((T.routeDifference A B Uf) z)
  exact (BlockLift.comp T Uf Ug).tv_isometry ((T.routeDifference A B Uf) z)

/-- If readout mismatch is bounded by `r` and exposed lift incoherence by `c`,
then full reconstructed-package mismatch is bounded by `r+c`. -/
theorem packageRouteDifference_bound
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (r c : Rat)
    (hRoute : T.RouteMismatchBound A B Uf r)
    (hLift : T.LiftExposureCertificate A B Uf Ug UhDir c) :
    RowTVBound (T.packageRouteDifference A B Uf Ug UhDir) (r + c) := by
  intro z
  rw [T.packageRouteDifference_decomposition A B Uf Ug UhDir]
  change tv (addRow ((T.packageReadoutTerm A B Uf Ug) z)
      ((T.packageLiftTerm A B Uf Ug UhDir) z)) ≤ r + c
  calc
    tv (addRow ((T.packageReadoutTerm A B Uf Ug) z)
      ((T.packageLiftTerm A B Uf Ug UhDir) z))
        ≤ tv ((T.packageReadoutTerm A B Uf Ug) z) +
          tv ((T.packageLiftTerm A B Uf Ug UhDir) z) := tv_add_le _ _
    _ ≤ r + c := by
      apply add_le_add
      · rw [T.packageReadoutTerm_rowTV A B Uf Ug z]
        exact hRoute z
      · exact hLift.exposure z

/-- With the same final lift on both routes, the lift term vanishes and the
package difference is exactly the Phase-2 reconstructed readout difference. -/
theorem packageRouteDifference_sharedLift
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) :
    T.packageRouteDifference A B Uf Ug (BlockLift.comp T Uf Ug) =
      T.reconstructedRouteDifference A B Uf (BlockLift.comp T Uf Ug) := by
  classical
  funext z w
  simp [packageRouteDifference, sequentialPackageRoute, directPackageRoute,
    reconstructedRouteDifference, routeDifference, subKernel, kernelComp,
    Finset.sum_sub_distrib, sub_mul]

/-- Shared final reconstruction preserves every maximum-row bound exactly. -/
theorem sharedLift_packageBound_iff
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (c : Rat) :
    RowTVBound
      (T.packageRouteDifference A B Uf Ug (BlockLift.comp T Uf Ug)) c ↔
      T.RouteMismatchBound A B Uf c := by
  rw [T.packageRouteDifference_sharedLift A B Uf Ug]
  exact T.sharedFinalLift_routeMismatchBound_iff A B Uf
    (BlockLift.comp T Uf Ug) c

/-- DLC-T9: full package mismatch is the sum of a readout-route term and a
final-lift term; their row bounds add, and the shared-lift specialization
recovers readout mismatch exactly. -/
theorem DLC_T9_reconstructed_package_defect_and_lift_coherence
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (r c : Rat)
    (hRoute : T.RouteMismatchBound A B Uf r)
    (hLift : T.LiftExposureCertificate A B Uf Ug UhDir c) :
    RowTVBound (T.packageRouteDifference A B Uf Ug UhDir) (r+c) ∧
    (∀ d, RowTVBound
      (T.packageRouteDifference A B Uf Ug (BlockLift.comp T Uf Ug)) d ↔
      T.RouteMismatchBound A B Uf d) :=
  ⟨T.packageRouteDifference_bound A B Uf Ug UhDir r c hRoute hLift,
   fun d => T.sharedLift_packageBound_iff A B Uf Ug d⟩


/-- Readout defect reconstructed through the independently selected direct
lift. -/
def packageReadoutTermDirect
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (UhDir : BlockLift Z Y T.composite) : Kernel Z Z :=
  kernelComp (T.routeDifference A B Uf) UhDir.weight

/-- Lift mismatch weighted by the staged rather than the direct top readout. -/
def packageLiftTermSequential
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite) : Kernel Z Z :=
  kernelComp (T.sequentialRoute A B Uf)
    (subKernel (BlockLift.comp T Uf Ug).weight UhDir.weight)

/-- Second exact package decomposition:
`(S-D) U_dir + S (U_seq-U_dir)`. -/
theorem packageRouteDifference_decomposition_via_directLift
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite) :
    T.packageRouteDifference A B Uf Ug UhDir =
      addKernel (T.packageReadoutTermDirect A B Uf UhDir)
        (T.packageLiftTermSequential A B Uf Ug UhDir) := by
  classical
  funext z w
  simp [packageRouteDifference, sequentialPackageRoute, directPackageRoute,
    packageReadoutTermDirect, packageLiftTermSequential, routeDifference,
    addKernel, subKernel, kernelComp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_sub, sub_mul]

/-- Consequently every package-level maximum-row bound is also a readout-level
bound.  Numerically, `RM_readout ≤ RM_package`. -/
theorem readoutBound_of_packageBound
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (c : Rat)
    (hPackage : RowTVBound
      (T.packageRouteDifference A B Uf Ug UhDir) c) :
    T.RouteMismatchBound A B Uf c := by
  intro z
  have hcontract := tv_stochastic_right_contraction
    ((T.packageRouteDifference A B Uf Ug UhDir) z)
    T.composite.stochasticKernel
  have hrow := hPackage z
  rw [← T.packageRouteDifference_pushforward A B Uf Ug UhDir]
  exact le_trans hcontract hrow

/-- The independently selected direct lift also preserves row TV of the
readout term exactly. -/
theorem packageReadoutTermDirect_rowTV
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (UhDir : BlockLift Z Y T.composite)
    (z : Z) :
    tv ((T.packageReadoutTermDirect A B Uf UhDir) z) =
      tv ((T.routeDifference A B Uf) z) := by
  change tv (BlockLift.reconstruct UhDir ((T.routeDifference A B Uf) z)) =
    tv ((T.routeDifference A B Uf) z)
  exact UhDir.tv_isometry ((T.routeDifference A B Uf) z)

/-- Phase-5 full normal form: readout mismatch is a lower bound on package
mismatch; two exact decompositions provide direct- and staged-weighted upper
bounds; sharing the final lift recovers exact equality. -/
theorem DLC_T9_full_package_coherence_normal_form
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top)
    (UhDir : BlockLift Z Y T.composite)
    (c : Rat)
    (hPackage : RowTVBound
      (T.packageRouteDifference A B Uf Ug UhDir) c) :
    T.RouteMismatchBound A B Uf c ∧
    T.packageRouteDifference A B Uf Ug UhDir =
      addKernel (T.packageReadoutTerm A B Uf Ug)
        (T.packageLiftTerm A B Uf Ug UhDir) ∧
    T.packageRouteDifference A B Uf Ug UhDir =
      addKernel (T.packageReadoutTermDirect A B Uf UhDir)
        (T.packageLiftTermSequential A B Uf Ug UhDir) :=
  ⟨T.readoutBound_of_packageBound A B Uf Ug UhDir c hPackage,
   T.packageRouteDifference_decomposition A B Uf Ug UhDir,
   T.packageRouteDifference_decomposition_via_directLift A B Uf Ug UhDir⟩

end ReachedTower

end LadderCompose
