import LadderCompose.UniversalComposition

namespace LadderCompose

universe u v w

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- Exact prototype retention: the prototype-induced macro kernel is the
identity on the reached fine carrier. -/
def RetentionZero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Prop :=
  kernelComp (kernelComp Uf.weight B.val) T.fine.qKernel =
    (identityKernel : Kernel X X)

/-- Every microstate stays in its own fine block after the downstream segment.
This is the pointwise structural content extracted from zero retention when the
prototype has full support. -/
def PointwiseClosed
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z) : Prop :=
  ∀ z, (T.ordinaryFineReadout B) z = dirac (T.fine.map z)

/-- Full support of every prototype on its declared fine fiber. -/
def FullFiberSupport
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine) : Prop :=
  ∀ x z, T.fine.map z = x → 0 < Uf.weight x z

/-- Full prototype support turns exact averaged retention into closure of each
microstate's fine block. -/
theorem pointwiseClosed_of_fullSupport_retentionZero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hsupp : T.FullFiberSupport Uf)
    (hret : T.RetentionZero B Uf) : T.PointwiseClosed B := by
  classical
  have hret' : kernelComp Uf.weight (T.ordinaryFineReadout B) =
      (identityKernel : Kernel X X) := by
    simpa only [RetentionZero, ordinaryFineReadout, kernelComp_assoc] using hret
  intro z
  funext y
  by_cases hy : y = T.fine.map z
  · subst y
    have hmass : rowMass ((T.ordinaryFineReadout B) z) = 1 := by
      unfold ordinaryFineReadout
      exact StochasticKernel.rowMass_rowMul (B.val z) T.fine.stochasticKernel |>.trans
        (B.row_mass_one z)
    have hzero : ∀ y : X, y ≠ T.fine.map z → (T.ordinaryFineReadout B) z y = 0 := by
      intro y hne
      have heq := congrFun (congrFun hret' (T.fine.map z)) y
      have hsum : (∑ w, Uf.weight (T.fine.map z) w *
          (T.ordinaryFineReadout B) w y) = 0 := by
        simpa [kernelComp, identityKernel, hne] using heq
      have hnonneg : ∀ w ∈ (Finset.univ : Finset Z),
          0 ≤ Uf.weight (T.fine.map z) w * (T.ordinaryFineReadout B) w y := by
        intro w _
        apply mul_nonneg (Uf.kernel.nonnegative _ _)
        unfold ordinaryFineReadout
        exact Finset.sum_nonneg (fun v _ => mul_nonneg (B.nonnegative w v)
          (T.fine.stochasticKernel.nonnegative v y))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum z (Finset.mem_univ z)
      exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hsupp _ z rfl))
    have hsum : ∑ y : X, (T.ordinaryFineReadout B) z y =
        (T.ordinaryFineReadout B) z (T.fine.map z) := by
      exact Finset.sum_eq_single (T.fine.map z)
        (fun w _ hw => hzero w hw) (by simp)
    simp [rowMass, hsum] at hmass
    simpa [dirac] using hmass
  · have heq := congrFun (congrFun hret' (T.fine.map z)) y
    have hsum : (∑ w, Uf.weight (T.fine.map z) w *
        (T.ordinaryFineReadout B) w y) = 0 := by
      simpa [kernelComp, identityKernel, hy] using heq
    have hnonneg : ∀ w ∈ (Finset.univ : Finset Z),
        0 ≤ Uf.weight (T.fine.map z) w * (T.ordinaryFineReadout B) w y := by
      intro w _
      apply mul_nonneg (Uf.kernel.nonnegative _ _)
      unfold ordinaryFineReadout
      exact Finset.sum_nonneg (fun v _ => mul_nonneg (B.nonnegative w v)
        (T.fine.stochasticKernel.nonnegative v y))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum z (Finset.mem_univ z)
    have hz : (T.ordinaryFineReadout B) z y = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hsupp _ z rfl))
    simpa [dirac, hy] using hz

/-- Proof-carrying bridge for the finite positivity argument:
full support plus zero retention forces pointwise block closure. The project
paper proves that implication directly; this structure exposes the conclusion
to downstream Lean theorems until the generic finite sum extraction is
internalized. -/
structure FullSupportRetentionCertificate
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) where
  fullSupport : T.FullFiberSupport Uf
  retentionZero : T.RetentionZero B Uf
  pointwiseClosed : T.PointwiseClosed B

/-- Exact prototype correctness for the arriving stochastic segment. -/
def PrototypeCorrect
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Prop :=
  kernelComp A.val (reconstructionProjection T.fine Uf) = A.val

/-- Pointwise closed blocks are strongly lumpable with the identity macro
transition. -/
theorem strongLumpability_of_pointwiseClosed
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (h : T.PointwiseClosed B) :
    T.StrongLumpabilityZero B := by
  intro z z' hzz
  rw [h z, h z', hzz]

/-- Full-support exact retention therefore supplies universal route
composition. -/
theorem universalComposable_of_fullSupportRetention
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (cert : T.FullSupportRetentionCertificate B Uf) :
    T.routeDifference A B Uf = zeroKernel Z Y := by
  have hstrong := T.strongLumpability_of_pointwiseClosed B cert.pointwiseClosed
  exact T.universalComposable_of_strongLumpability B Uf hstrong A

/-- If the arriving rows are already fixed by the fine reconstruction, the
specific route is exact even when the downstream kernel is not lumpable. -/
theorem routeDifference_zero_of_prototypeCorrect
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hA : T.PrototypeCorrect A Uf) :
    T.routeDifference A B Uf = zeroKernel Z Y := by
  rw [T.routeDifference_closed_form A B Uf]
  unfold closedFormDifference PrototypeCorrect at *
  have hleft :
      kernelComp A.val
        (subKernel (reconstructionProjection T.fine Uf)
          (identityKernel : Kernel Z Z)) = zeroKernel Z Z := by
    rw [kernelComp_right_sub, hA, kernelComp_identity, subKernel_self]
  rw [hleft, zero_kernelComp, zero_kernelComp]

/-- DLC-T6 positive spine: full-support zero retention implies pointwise
closure, which implies strong lumpability and hence universal composability.
The first implication is carried by the finite positivity certificate above;
its exact mathematical proof and exhaustive audit are in the dossier. -/
theorem DLC_T6_closure_lumpability_composition_spine
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (cert : T.FullSupportRetentionCertificate B Uf) :
    T.StrongLumpabilityZero B ∧ T.UniversalIncomingComposable B Uf := by
  have hstrong := T.strongLumpability_of_pointwiseClosed B cert.pointwiseClosed
  exact ⟨hstrong, T.universalComposable_of_strongLumpability B Uf hstrong⟩

/-- The closure spine from the two mathematical hypotheses alone. -/
theorem DLC_T6_closure_lumpability_composition_spine_proved
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hsupp : T.FullFiberSupport Uf)
    (hret : T.RetentionZero B Uf) :
    T.PointwiseClosed B ∧ T.StrongLumpabilityZero B ∧
      T.UniversalIncomingComposable B Uf := by
  have hclosed := T.pointwiseClosed_of_fullSupport_retentionZero B Uf hsupp hret
  have hstrong := T.strongLumpability_of_pointwiseClosed B hclosed
  exact ⟨hclosed, hstrong, T.universalComposable_of_strongLumpability B Uf hstrong⟩

end ReachedTower

/-- Abstract exact collision lemma behind DLC-T7. If two contexts carry the
same intermediate audit pair but different route values, no single-valued
function of that pair can recover both route values. -/
theorem no_function_of_two_audits_of_collision
    (delta epsilon rm₁ rm₂ : Rat)
    (hne : rm₁ ≠ rm₂) :
    ¬ ∃ F : Rat → Rat → Rat,
      F delta epsilon = rm₁ ∧ F delta epsilon = rm₂ := by
  intro h
  obtain ⟨F, h₁, h₂⟩ := h
  exact hne (h₁.symm.trans h₂)

/-- Stable theorem-family name for the top-context audit-independence law. -/
theorem DLC_T7_top_context_audit_independence
    (delta epsilon rm₁ rm₂ : Rat)
    (hne : rm₁ ≠ rm₂) :
    ¬ ∃ F : Rat → Rat → Rat,
      F delta epsilon = rm₁ ∧ F delta epsilon = rm₂ :=
  no_function_of_two_audits_of_collision delta epsilon rm₁ rm₂ hne

end LadderCompose
