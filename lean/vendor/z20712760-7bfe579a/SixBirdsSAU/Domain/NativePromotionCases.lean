import SixBirdsSAU.Framework.NativePromotionBridge
import SixBirdsSAU.Domain.NativeJetCases
import SixBirdsSAU.Domain.NativeGraphCases
import SixBirdsSAU.Domain.NativeGaloisOutputCases

/-!
The existing original case submissions instantiate the promotion construction
whose lower side is a complete native profile. Transport maps the actual proof
options field by field; it does not substitute an available certificate for a
missing submission. Both the original expression and every original candidate
are retained. IB policies and compared-state ledgers are unchanged.
-/
noncomputable section
namespace SixBirdsSAU.Domain.NativePromotionCases
open Framework Framework.NativePromotionBridge Framework.NativeTheoryJudgment
open Polynomial GaloisRoots

theorem imaginary_validated :
    (numericRaw NativeTheoryCases.originalInstance NativeTheoryCases.imaginaryRealization (Equiv.refl _)).Validated
      (numericDeclaration NativeTheoryCases.originalInstance NativeTheoryCases.imaginaryRealization (Equiv.refl _)
        NativeTheoryCases.comparedStates
        (DeclaredInstrumentJudgment.certificateScope LicensedCases.imaginaryContext
          ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer)
        DeclaredInstrumentCases.imaginaryInstrument) :=
  (numeric_useful_preserved _ _ _ _ _ _).mpr NativeTheoryCases.original_native_license

theorem polynomial_validated (x : ℝ) :
    (numericRaw (AuditedErasureCases.coefficientInstance x) (NativeJetCases.realization x) (Equiv.refl _)).Validated
      (numericDeclaration (AuditedErasureCases.coefficientInstance x) (NativeJetCases.realization x) (Equiv.refl _)
        (NativeJetCases.comparedStates x) (NativeJetCases.bridgeScope x) (NativeJetCases.bridgeInstrument x)) :=
  (numeric_useful_preserved _ _ _ _ _ _).mpr (NativeJetCases.original_native_useful x)


def extraBridge : RepresentationContext
    (numericProblem NativeLowerProfileCases.extraContent (NativeLowerProfile.emptyScope _)) () :=
  ProfileTransfer.reprofile LicensedCases.imaginaryContext
    (numericProblem NativeLowerProfileCases.extraContent (NativeLowerProfile.emptyScope _)) () id

def extraPackage : Package NativeLowerProfileCases.extraContent (NativeLowerProfile.emptyScope _)
    NativeTheoryCases.originalDescriptor where
  coherent := ⟨fun _ => Iff.rfl, fun _ => Classical.not_not⟩
  bridge := extraBridge
  native := {
    transition := NativeTheoryCases.imaginaryRealization.transition
    lowerState := NativeTheoryCases.imaginaryRealization.lowerState
    promotedState := NativeTheoryCases.imaginaryRealization.promotedState
    lowerRead := NativeTheoryCases.imaginaryRealization.lowerRead
    promotedRead := NativeTheoryCases.imaginaryRealization.promotedRead
    lowerCommutes := NativeTheoryCases.imaginaryRealization.lowerCommutes
    promotedCommutes := NativeTheoryCases.imaginaryRealization.promotedCommutes }
  lowerTheory := rfl

theorem extra_answer_resolution :
    ProfileAcceptedAnswer
      (numericProblem NativeLowerProfileCases.extraContent (NativeLowerProfile.emptyScope _)) ()
      ImaginaryDefinitions.rootAnswer :=
  (accepted_answer_iff _ _ extraPackage.coherent _).mpr
    ((NativeLowerProfile.native_answer_iff _ _ _).mp NativeLowerProfileCases.extra_content_answer)

theorem extra_field_transport (field : CertificateField)
    (proof : LicensedCases.imaginaryContext.FieldPasses ImaginaryDefinitions.quarterTurn
      ImaginaryDefinitions.rootAnswer field) :
    extraBridge.FieldPasses ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer field := by
  cases field with
  | saturation => exact proof
  | strictness => exact proof
  | nonDescent => exact proof
  | descent => exact ⟨proof.1, extra_answer_resolution, proof.2.2⟩
  | resolution => exact extra_answer_resolution
  | audit => exact proof

def extraRaw (submission : SubmittedCertificate LicensedCases.imaginaryContext
    ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer) : Raw extraPackage where
  promoted := ImaginaryDefinitions.quarterTurn
  answer := ImaginaryDefinitions.rootAnswer
  typing := ⟨NativeTheoryCases.originalInstance.typing.interpretation,
    NativeTheoryCases.originalInstance.typing.structureEquiv,
    NativeTheoryCases.originalInstance.typing.expressionEquiv,
    NativeTheoryCases.originalInstance.typing.selected,
    NativeTheoryCases.originalInstance.typing.roles⟩
  submission := ⟨fun field => (submission.evidence field).map (fun proof => ⟨extra_field_transport field proof.down⟩)⟩

def extraDeclaration : Declaration extraPackage where
  states := NativeTheoryCases.comparedStates
  scope :=
    ⟨(DeclaredInstrumentJudgment.certificateScope LicensedCases.imaginaryContext
      ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer).ledger, [], fun _ _ => False⟩
  instrument :=
    ⟨DeclaredInstrumentCases.imaginaryInstrument.vis, DeclaredInstrumentCases.imaginaryInstrument.theta,
      DeclaredInstrumentCases.imaginaryInstrument.bridgePolicy, DeclaredInstrumentCases.imaginaryInstrument.auditPolicy,
      DeclaredInstrumentCases.imaginaryInstrument.sourcePolicy, DeclaredInstrumentCases.imaginaryInstrument.nonclaimRegister⟩

theorem extra_preserves_evidence_presence (submission : SubmittedCertificate LicensedCases.imaginaryContext
    ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer) (field : CertificateField) :
    ((extraRaw submission).submission.evidence field).isSome = (submission.evidence field).isSome := by
  simp [extraRaw]

theorem extra_validated : (extraRaw DeclaredInstrumentCases.imaginarySubmission).Validated extraDeclaration := by
  refine ⟨?_, NativeTheoryCases.original_instrument_ready,
    NativeTheoryCases.native_package_audits _, NativeTheoryCases.original_comparisons_declared⟩
  intro field
  rw [extra_preserves_evidence_presence]
  exact NativeTheoryCases.original_validated field

/-- The lower instrument's additional content survives the soundness landing. -/
theorem extra_native_landing :
    Claims (NativeLowerProfile.context NativeLowerProfileCases.extraContent) (NativeLowerProfile.emptyScope _)
      NativeLowerProfileCases.extraContent.theory NativeLowerProfileCases.extraContent.instrument
      (.answer ImaginaryDefinitions.rootAnswer) PaperClaimStatus.accepted ∧
    NativeLowerProfileCases.extraContent.instrument.vis (.inr ()) = .outside ∧
    ¬ NativeLowerProfileCases.extraContent.instrument.theta (.inr ()) ∧
    NativeLowerProfileCases.extraContent.instrument.nonclaimRegister (.inr ()) :=
  ⟨validated_lower_answer _ extraDeclaration extra_validated,
    NativeLowerProfileCases.extra_content_retained⟩

theorem extra_missing_submission_blocks :
    ¬ (extraRaw (emptySubmission LicensedCases.imaginaryContext ImaginaryDefinitions.quarterTurn
      ImaginaryDefinitions.rootAnswer)).Validated extraDeclaration := by
  intro checked
  have absent := checked.1 .saturation
  rw [extra_preserves_evidence_presence] at absent
  change false = true at absent
  cases absent

/-- Allowing every threshold cannot disguise the original failed root candidates. -/
theorem permissive_threshold_incoherent :
    ¬ NativeLowerProfile.Coherence (NativeLowerProfile.permissiveMetadata NativeLowerProfileCases.imaginary) := by
  intro coherent
  have passing := (coherent.threshold (.candidate id)).mp True.intro
  exact NativeLowerProfileCases.imaginary_saturated id passing

theorem permissive_profile_cannot_assemble :
    ¬ Nonempty (Package (NativeLowerProfile.permissiveMetadata NativeLowerProfileCases.imaginary)
      (NativeLowerProfile.emptyScope _) NativeTheoryCases.originalDescriptor) := by
  rintro ⟨B⟩
  exact permissive_threshold_incoherent B.coherent

variable {k : Type u} [Field k] {V : Type v} {E : Type w}

theorem graph_validated (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k)
    (γ : GraphCohomology.Cycle G k) (nonzero : GraphCohomology.period γ a ≠ 0) :
    (numericRaw (NativeGraphCases.originalInstance G a γ nonzero) (NativeGraphCases.realization G a) (Equiv.refl _)).Validated
      (numericDeclaration (NativeGraphCases.originalInstance G a γ nonzero) (NativeGraphCases.realization G a) (Equiv.refl _)
        (NativeGraphCases.comparedStates a) (NativeGraphCases.bridgeScope G a γ) (NativeGraphCases.bridgeInstrument G a γ)) :=
  (numeric_useful_preserved _ _ _ _ _ _).mpr (NativeGraphCases.original_native_useful G a γ nonzero)

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem galois_all_queries_validated (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (q : NativeGaloisOutputCases.Query L) (value : NativeGaloisOutputCases.Downstairs (K := K) q)
    (equal : NativeGaloisOutputCases.embed q value = NativeGaloisOutputCases.evaluate (K := K) q α)
    (audited : ProblemDefinitions.outputAudit α (NativeGaloisOutputCases.output q value)) :
    (numericRaw (NativeGaloisOutputCases.queryInstance p irreducible degree α β rootα rootβ different q value equal audited)
      (NativeGaloisOutputCases.realization p α q) (Equiv.refl _)).Validated
      (numericDeclaration (NativeGaloisOutputCases.queryInstance p irreducible degree α β rootα rootβ different q value equal audited)
        (NativeGaloisOutputCases.realization p α q) (Equiv.refl _)
        (NativeGaloisOutputCases.states p α β rootα rootβ)
        (NativeGaloisOutputCases.scope p α q value) (NativeGaloisOutputCases.instrument p α q value)) :=
  (numeric_useful_preserved _ _ _ _ _ _).mpr
    (NativeGaloisOutputCases.native_useful p irreducible degree α β rootα rootβ different q value equal audited)

omit [Field k] [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] in
/-- A missing original field stays missing after the numerical/native transport. -/
theorem original_missing_field_retained {T : SignatureSyntax.ErasedProfile} (C : AuditedErasure.RawInstance T)
    (R : InterfaceRealization C.bridge) (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier)
    (field : CertificateField) (missing : (C.submission.evidence field).isSome = false) :
    ((numericRaw C R carrier).submission.evidence field).isSome = false :=
  (numeric_evidence_presence C R carrier field).trans missing

end SixBirdsSAU.Domain.NativePromotionCases
end
