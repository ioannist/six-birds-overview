import SixBirdsSAU.Framework.NativeLowerProfile
import SixBirdsSAU.Domain.LowerInstrumentCases

/-!
Standalone original lower profiles: literal imaginary, real polynomial, actual
base-field root-use and graph descent. Candidate classes, target values and
numerical defects are unchanged. Source carrier binding is stored in the
profile. Promotion visibility records preserve the actual original audit.
-/
noncomputable section
namespace SixBirdsSAU.Domain.NativeLowerProfileCases
open Framework ImaginaryDefinitions

/-- This lower profile requires no promotion object or certificate argument. -/
def imaginary : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile literalProfile () NativeTheoryCases.lowerPackage (Equiv.refl _)

theorem imaginary_saturated : NativeLowerProfile.saturated imaginary := literalProfile_saturated

theorem imaginary_answer :
    Claims (NativeLowerProfile.context imaginary) (NativeLowerProfile.emptyScope imaginary) imaginary.theory
      (NativeLowerProfile.nativeInstrument imaginary) (.answer rootAnswer) PaperClaimStatus.accepted :=
  (NativeLowerProfile.numeric_native_answer_iff literalProfile () NativeTheoryCases.lowerPackage (Equiv.refl _) _).mpr
    rootAnswer_accepted

theorem imaginary_candidates_excluded (H : RealShadow → RealShadow) :
    ¬ Claims (NativeLowerProfile.context imaginary) (NativeLowerProfile.emptyScope imaginary) imaginary.theory
      (NativeLowerProfile.nativeInstrument imaginary) (.candidate H) PaperClaimStatus.accepted :=
  NativeLowerProfile.saturation_blocks_candidate imaginary _ imaginary_saturated H

theorem imaginary_has_no_bridges : imaginary.instrument.Bridge = Empty := rfl

/-- The complete instrument can contain more than candidate/answer content. -/
def extraInstrument : Instrument where
  Theory := imaginary.instrument.Theory
  Claim := imaginary.instrument.Claim ⊕ Unit
  Bridge := imaginary.instrument.Bridge
  vis := fun content => match content with
    | .inl query => imaginary.instrument.vis query
    | .inr _ => .outside
  theta := fun content => match content with
    | .inl query => imaginary.instrument.theta query
    | .inr _ => False
  bridgePolicy := imaginary.instrument.bridgePolicy
  sourcePolicy := fun content => match content with
    | .inl query => imaginary.instrument.sourcePolicy query
    | .inr _ => False
  auditPolicy := fun content => match content with
    | .inl query => imaginary.instrument.auditPolicy query
    | .inr _ => False
  nonclaimRegister := fun content => match content with
    | .inl query => imaginary.instrument.nonclaimRegister query
    | .inr _ => True

def extraContent : NativeLowerProfile.Profile :=
  { imaginary with instrument := extraInstrument, query := fun query => .inl (imaginary.query query) }

theorem extra_content_retained :
    (NativeLowerProfile.nativeInstrument extraContent).vis (.inr ()) = .outside ∧
    ¬ (NativeLowerProfile.nativeInstrument extraContent).theta (.inr ()) ∧
    (NativeLowerProfile.nativeInstrument extraContent).nonclaimRegister (.inr ()) :=
  ⟨rfl, not_false, True.intro⟩

theorem extra_content_preserves_answers (a : RootCompositeAnswer) :
    NativeLowerProfile.acceptedAnswer extraContent (NativeLowerProfile.emptyScope _) a ↔
      NativeLowerProfile.acceptedAnswer imaginary (NativeLowerProfile.emptyScope _) a := Iff.rfl

theorem extra_content_answer :
    Claims (NativeLowerProfile.context extraContent) (NativeLowerProfile.emptyScope _) extraContent.theory
      (NativeLowerProfile.nativeInstrument extraContent) (.answer rootAnswer) PaperClaimStatus.accepted :=
  (NativeLowerProfile.native_answer_iff _ _ _).mpr
    ((extra_content_preserves_answers _).mpr ((NativeLowerProfile.native_answer_iff _ _ _).mp imaginary_answer))


/-- Transport the original suppressed I0, retaining its audited return relation. -/
def suppressedImaginary : NativeLowerProfile.Profile :=
  NativeLowerProfile.promotionProfile LowerInstrumentCases.originalBridge NativeTheoryCases.lowerPackage (Equiv.refl _)
    LowerInstrumentCases.suppressedOriginal

theorem suppressed_records_pass_original_I0_audit (U : LowerInstrumentCases.originalBridge.Structure)
    (a : Ans0 literalProfile ())
    (record : (LowerInstrumentJudgment.returnScope LowerInstrumentCases.originalBridge quarterTurn rootAnswer).records U a) :
    LowerInstrumentCases.suppressedOriginal.auditPolicy (.answer a) := by
  have same : a = rootAnswer := record.2.1
  subst a
  exact rootAnswer_accepted.2.2.2.1

def suppressedScope : NativeLowerProfile.Scope suppressedImaginary :=
  NativeLowerProfile.promotionScope LowerInstrumentCases.originalBridge NativeTheoryCases.lowerPackage (Equiv.refl _)
    (LowerInstrumentJudgment.returnScope LowerInstrumentCases.originalBridge quarterTurn rootAnswer)
    LowerInstrumentCases.suppressedOriginal suppressed_records_pass_original_I0_audit

theorem suppressed_answer :
    Claims (NativeLowerProfile.context suppressedImaginary) suppressedScope suppressedImaginary.theory
      (NativeLowerProfile.nativeInstrument suppressedImaginary) (.answer rootAnswer) PaperClaimStatus.accepted :=
  (NativeLowerProfile.promotion_native_answer_iff LowerInstrumentCases.originalBridge NativeTheoryCases.lowerPackage
    _ _ LowerInstrumentCases.suppressedProfileRealization suppressed_records_pass_original_I0_audit _).mpr
    rootAnswer_accepted

theorem suppressed_returns_original_audited_answer :
    ∃ U ∈ suppressedScope.bridges, suppressedImaginary.instrument.bridgePolicy U ∧
      LowerInstrumentCases.originalBridge.returns
        (LowerInstrumentCases.originalBridge.expression U) rootAnswer ∧
      LowerInstrumentCases.originalBridge.AuditPasses U rootAnswer := by
  have accepted := (NativeLowerProfile.native_answer_iff _ _ _).mp suppressed_answer
  have visible : suppressedImaginary.vis (.answer rootAnswer) ≠ .visible := by
    change LowerInstrumentCases.suppressedOriginal.vis (.answer rootAnswer) ≠ .visible
    rw [LowerInstrumentCases.suppressed_visibility_has_actual_return.1]
    decide
  obtain ⟨U, member, allowed, ⟨returned, audited⟩, _⟩ :=
    NativeLowerProfile.bridged_answer_has_return suppressedImaginary suppressedScope rootAnswer visible accepted
  exact ⟨U, member, allowed, returned, audited⟩

theorem suppressed_missing_records_rejected :
    ¬ Claims (NativeLowerProfile.context suppressedImaginary) (NativeLowerProfile.emptyScope suppressedImaginary) suppressedImaginary.theory
      (NativeLowerProfile.nativeInstrument suppressedImaginary) (.answer rootAnswer) PaperClaimStatus.accepted := by
  intro accepted
  apply NativeLowerProfile.hidden_answer_missing_records_blocks suppressedImaginary rootAnswer _
    ((NativeLowerProfile.native_answer_iff _ _ _).mp accepted)
  change LowerInstrumentCases.suppressedOriginal.vis (.answer rootAnswer) ≠ .visible
  rw [LowerInstrumentCases.suppressed_visibility_has_actual_return.1]
  decide

/-- The actual selected quarter-turn bridge is present before permission denial. -/
def originalPromotion : NativeLowerProfile.Profile :=
  NativeLowerProfile.promotionProfile LowerInstrumentCases.originalBridge NativeTheoryCases.lowerPackage
    (Equiv.refl _) LowerInstrumentCases.originalInstrument

theorem original_promotion_answer :
    Claims (NativeLowerProfile.context originalPromotion) (NativeLowerProfile.emptyScope _) originalPromotion.theory
      (NativeLowerProfile.nativeInstrument originalPromotion) (.answer rootAnswer) PaperClaimStatus.accepted :=
  (NativeLowerProfile.promotion_native_answer_iff LowerInstrumentCases.originalBridge
    NativeTheoryCases.lowerPackage (LowerInstrumentJudgment.emptyScope _) _
    LowerInstrumentCases.originalProfileRealization
    (fun _ _ wrong => False.elim wrong) rootAnswer).mpr rootAnswer_accepted

def deniedOriginal : NativeLowerProfile.Profile := NativeLowerProfile.denyBridges originalPromotion

theorem denial_changes_actual_bridge_permission :
    originalPromotion.instrument.bridgePolicy quarterTurn ∧
    ¬ deniedOriginal.instrument.bridgePolicy quarterTurn := ⟨rfl, not_false⟩

theorem denied_original_instrument_retained :
    NativeLowerProfile.nativeInstrument deniedOriginal =
      LowerInstrumentJudgment.nativeInstrument LowerInstrumentCases.originalBridge
        NativeTheoryCases.lowerPackage LowerInstrumentCases.deniedInstrument := rfl

theorem visible_answer_survives_all_bridge_denial :
    Claims (NativeLowerProfile.context deniedOriginal) (NativeLowerProfile.emptyScope _) deniedOriginal.theory
      (NativeLowerProfile.nativeInstrument deniedOriginal) (.answer rootAnswer) PaperClaimStatus.accepted := by
  apply (NativeLowerProfile.native_answer_iff _ _ _).mpr
  apply NativeLowerProfile.visible_answer_survives_bridge_denial originalPromotion
    (NativeLowerProfile.emptyScope _) rootAnswer _
    ((NativeLowerProfile.native_answer_iff _ _ _).mp original_promotion_answer)
  classical
  change (if literalProfile.visibleOrBridged () rootAnswer then Visibility.visible else Visibility.outside) = .visible
  simp [rootAnswer_accepted.1]


theorem original_carrier_cannot_be_empty (F : NativeLowerProfile.Profile)
    (originalData : F.data = NativeLowerProfile.numericData literalProfile)
    (emptyTheory : F.theory = LensDistinctionCases.emptyPackage) : False := by
  have carrier := F.carrier
  rw [originalData, emptyTheory] at carrier
  have impossible : Empty := carrier (realState Cases.Imaginary.Y3.zero)
  cases impossible

/-- All policies remain present, but no actual instrument theory index exists. -/
def emptyIndexInstrument : Instrument := { imaginary.instrument with Theory := Empty }

theorem empty_index_cannot_form_profile (F : NativeLowerProfile.Profile)
    (wrongInstrument : F.instrument = emptyIndexInstrument) : False := by
  have index := F.instrumentTheory
  rw [wrongInstrument] at index
  exact Empty.elim index


def polynomial (x : ℝ) : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile (ProfileTransferCases.coefficientProfile x) ()
    (LowerInstrumentCases.coefficientLowerPackage x) (Equiv.refl _)

theorem polynomial_answer (x : ℝ) :
    Claims (NativeLowerProfile.context (polynomial x)) (NativeLowerProfile.emptyScope _) (polynomial x).theory
      (NativeLowerProfile.nativeInstrument (polynomial x)) (.answer (PolynomialJets.derivativeAnswer x))
      PaperClaimStatus.accepted :=
  (NativeLowerProfile.numeric_native_answer_iff (ProfileTransferCases.coefficientProfile x) () _ (Equiv.refl _) _).mpr
    (ProfileTransferCases.coefficient_answer_accepted x)

theorem polynomial_saturated (x : ℝ) : NativeLowerProfile.saturated (polynomial x) :=
  ProfileTransferCases.coefficient_saturated x

variable {K : Type u} [Field K] {Lfield : Type v} [Field Lfield] [Algebra K Lfield]
  [FiniteDimensional K Lfield] [IsGalois K Lfield]
open Polynomial

/-- Actual base scalars, with the original root-defect family as completion. -/
def rootLowerPackage (p : K[X]) : TheoryPackage :=
  LensDistinctions.fullPackage (id : K → K)
    (fun _ => GaloisRoots.ProblemDefinitions.rootDefect p)
    (fun defect => ∀ a, defect a = 0 ↔ p.eval a = 0)

theorem root_package_audit (p : K[X]) (a : K) :
    (rootLowerPackage p).auditFunctional ((rootLowerPackage p).completion a) :=
  GaloisRoots.ProblemDefinitions.root_defect_zero_iff p

def galois (p : K[X]) : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile (GaloisRoots.ProblemDefinitions.rootUseProblem (L := Lfield) p) ()
    (rootLowerPackage p) (Equiv.refl _)

omit [IsGalois K Lfield] in
theorem galois_answer (p : K[X]) (a : GaloisRoots.ProblemDefinitions.RootUseAnswer K Lfield) :
    Claims (NativeLowerProfile.context (galois (Lfield := Lfield) p)) (NativeLowerProfile.emptyScope _) (galois (Lfield := Lfield) p).theory
      (NativeLowerProfile.nativeInstrument (galois (Lfield := Lfield) p)) (.answer a) PaperClaimStatus.accepted ↔
      aeval a.root p = 0 ∧ GaloisRoots.ProblemDefinitions.outputAudit a.root a.output ∧
        a.root ∉ Set.range (algebraMap K Lfield) :=
  (NativeLowerProfile.numeric_native_answer_iff
    (GaloisRoots.ProblemDefinitions.rootUseProblem (L := Lfield) p) ()
    (rootLowerPackage p) (Equiv.refl _) a).trans
    (GaloisRoots.ProblemDefinitions.root_answer_accepted_iff p a)

omit [IsGalois K Lfield] in
theorem galois_saturated (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree) :
    NativeLowerProfile.saturated (galois (Lfield := Lfield) p) :=
  GaloisRoots.ProblemDefinitions.root_use_saturated (L := Lfield) p irreducible degree

theorem galois_trace_answer (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α : Lfield) (root : aeval α p = 0) :
    Claims (NativeLowerProfile.context (galois (Lfield := Lfield) p)) (NativeLowerProfile.emptyScope _) (galois (Lfield := Lfield) p).theory
      (NativeLowerProfile.nativeInstrument (galois (Lfield := Lfield) p))
      (.answer (GaloisRoots.ProblemDefinitions.traceAnswer (K := K) α)) PaperClaimStatus.accepted :=
  (NativeLowerProfile.numeric_native_answer_iff
    (GaloisRoots.ProblemDefinitions.rootUseProblem (L := Lfield) p) ()
    (rootLowerPackage p) (Equiv.refl _) _).mpr
    (GaloisRoots.ProblemDefinitions.trace_answer_accepted p irreducible degree α root)

variable {k : Type w} [Field k] {V : Type x} {E : Type y}

/-- Actual potentials, with the same graph/cochain's exact numerical defect. -/
def graphLowerPackage (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) : TheoryPackage :=
  LensDistinctions.fullPackage (id : GraphCohomology.Potential V k → GraphCohomology.Potential V k)
    (fun _ => GraphCohomology.ProblemDefinitions.potentialDefect G a)
    (fun defect => ∀ φ, defect φ = 0 ↔ GraphCohomology.coboundary G φ = a)

theorem graph_package_audit (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k)
    (φ : GraphCohomology.Potential V k) :
    (graphLowerPackage G a).auditFunctional ((graphLowerPackage G a).completion φ) :=
  GraphCohomology.ProblemDefinitions.potential_defect_zero_iff G a

def graph (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile (GraphCohomology.ProblemDefinitions.descentUseProblem G) a
    (graphLowerPackage G a) (Equiv.refl _)

theorem graph_answer (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k)
    (answer : GraphCohomology.DescentAnswer G k) :
    Claims (NativeLowerProfile.context (graph G a)) (NativeLowerProfile.emptyScope _) (graph G a).theory
      (NativeLowerProfile.nativeInstrument (graph G a)) (.answer answer) PaperClaimStatus.accepted ↔
      GraphCohomology.answerPasses G a answer :=
  (NativeLowerProfile.numeric_native_answer_iff
    (GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G) a
    (graphLowerPackage G a) (Equiv.refl _) answer).trans
    (GraphCohomology.ProblemDefinitions.descent_answer_accepted_iff G a answer)

theorem graph_saturated_iff (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) :
    NativeLowerProfile.saturated (graph G a) ↔ GraphCohomology.classOf (k := k) G a ≠ 0 :=
  GraphCohomology.ProblemDefinitions.descent_use_saturated_iff G a

theorem graph_positive_answer (G : GraphCohomology.Graph V E) (φ : GraphCohomology.Potential V k) :
    Claims (NativeLowerProfile.context (graph G (GraphCohomology.coboundary G φ))) (NativeLowerProfile.emptyScope _)
      (graph G (GraphCohomology.coboundary G φ)).theory
      (NativeLowerProfile.nativeInstrument (graph G (GraphCohomology.coboundary G φ))) (.answer (.inl φ))
      PaperClaimStatus.accepted :=
  (graph_answer G _ _).mpr rfl

theorem graph_negative_answer (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k)
    (γ : GraphCohomology.Cycle G k) (nonzero : GraphCohomology.period γ a ≠ 0) :
    Claims (NativeLowerProfile.context (graph G a)) (NativeLowerProfile.emptyScope _) (graph G a).theory
      (NativeLowerProfile.nativeInstrument (graph G a)) (.answer (.inr γ)) PaperClaimStatus.accepted :=
  (graph_answer G a _).mpr nonzero


theorem zero_period_metadata_checks (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) :
    NativeLowerProfile.answerChecks (NativeLowerProfile.permissiveMetadata (graph G a))
      (NativeLowerProfile.emptyScope _) (.inr (0 : GraphCohomology.Cycle G k)) :=
  NativeLowerProfile.permissive_answer_checks _ _

theorem zero_period_rejected_despite_permissions (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) :
    ¬ Claims (NativeLowerProfile.context (NativeLowerProfile.permissiveMetadata (graph G a)))
      (NativeLowerProfile.emptyScope _) (graph G a).theory
      (NativeLowerProfile.nativeInstrument (NativeLowerProfile.permissiveMetadata (graph G a)))
      (.answer (.inr (0 : GraphCohomology.Cycle G k))) PaperClaimStatus.accepted := by
  apply NativeLowerProfile.threshold_failure_blocks_answer
  change GraphCohomology.ProblemDefinitions.descentAnswerDefect G a (.inr 0) ≠ 0
  intro passes
  have accepted := (GraphCohomology.ProblemDefinitions.descent_answer_defect_zero_iff G a (.inr 0)).mp passes
  simp [GraphCohomology.answerPasses, GraphCohomology.period] at accepted


end SixBirdsSAU.Domain.NativeLowerProfileCases
end
