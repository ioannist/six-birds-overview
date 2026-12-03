import SixBirdsSAU.Framework.NativeLowerProfile

/-!
A promotion starts from the complete native lower profile and its actual I0,
including content outside candidate/answer queries. The certificate's numerical
view is extracted from that same profile; coherence concerns components of the
instrument, not an assumed accepted answer or usefulness conclusion. No unused
selected-bridge permission is added to direct lower-answer acceptance.

Native package audits, a real comparison witness ledger and all declared IB
policies remain separate checks on submitted evidence. This is the registered
mathematical judgment; external recognition and complete symbolic erasure are
separate obligations.
-/
noncomputable section
namespace SixBirdsSAU.Framework.NativePromotionBridge
open AuditedErasure NativeTheoryJudgment

variable (F : NativeLowerProfile.Profile) (Γ₀ : NativeLowerProfile.Scope F)

/-- Extract the posed problem without replacing its complete native instrument. -/
def numericProblem : LowerProblemProfile where
  LowerTheory := F.data.LowerCarrier
  Instrument := {I : Instrument // I = F.instrument}
  Problem := Unit
  Candidate := fun _ => F.data.Candidate F.problem
  Answer := fun _ => F.data.Answer F.problem
  Defect := fun _ => F.data.Defect F.problem
  lowerDefect := fun _ => F.data.candidateDefect F.problem
  answerDefect := fun _ => F.data.answerDefect F.problem
  lowerEvaluation := fun _ => F.data.evalTheta F.problem
  visibleOrBridged := fun _ => NativeLowerProfile.visibilityPasses F Γ₀
  sourcePolicy := fun _ a => F.sourcePolicy (.answer a)
  auditPolicy := fun _ a => F.auditPolicy (.answer a)
  lowerNonclaims := fun _ => F.data.nonclaims F.problem

theorem candidate_passes_iff (s : F.data.Candidate F.problem) :
    CandidatePasses (numericProblem F Γ₀) () s ↔ NativeLowerProfile.candidatePasses F s := Iff.rfl

theorem saturation_iff :
    ProfileSaturated (numericProblem F Γ₀) () ↔ NativeLowerProfile.saturated F := Iff.rfl

theorem accepted_answer_iff (coherent : NativeLowerProfile.Coherence F)
    (a : F.data.Answer F.problem) :
    ProfileAcceptedAnswer (numericProblem F Γ₀) () a ↔ NativeLowerProfile.acceptedAnswer F Γ₀ a :=
  (NativeLowerProfile.coherent_answer_iff F Γ₀ coherent a).symm

/-- All lower answers and candidates are those of the original complete profile.
The package equation binds the full lower theory value, not merely its carrier. -/
structure Package (E : SignatureSyntax.ErasedProfile) where
  coherent : NativeLowerProfile.Coherence F
  bridge : RepresentationContext (numericProblem F Γ₀) ()
  native : InterfaceRealization bridge
  lowerTheory : native.transition.lower = F.theory

variable {F Γ₀} {E : SignatureSyntax.ErasedProfile}

structure Raw (B : Package F Γ₀ E) where
  promoted : B.bridge.Structure
  answer : F.data.Answer F.problem
  typing : SelectedTyping B.bridge promoted E
  submission : SubmittedCertificate B.bridge promoted answer

def Raw.instance {B : Package F Γ₀ E} (C : Raw B) : RawInstance E :=
  ⟨numericProblem F Γ₀, (), B.bridge, C.promoted, C.answer, C.typing, C.submission⟩

/-- The actual finite scope, bridge instrument and native package audit ledger. -/
structure Declaration (B : Package F Γ₀ E) where
  states : List B.bridge.State
  scope : DeclaredInstrumentJudgment.Scope B.bridge
  instrument : DeclaredInstrumentJudgment.InstrumentFor B.bridge

variable {B : Package F Γ₀ E} (C : Raw B) (D : Declaration B)

/-- Validation never follows from a package name or mathematical evidence elsewhere. -/
def Raw.Validated : Prop :=
  C.submission.Validated ∧ instrumentReady C.instance D.scope D.instrument ∧
    B.native.packageAudits D.states ∧ comparisonsDeclared C.instance D.states

theorem validated_useful (checked : C.Validated D) :
    Claims (NativeTheoryJudgment.context C.instance B.native D.states D.instrument)
      D.scope B.native.transition (NativeTheoryJudgment.nativeInstrument B.native D.instrument)
      .useful PaperClaimStatus.accepted :=
  (native_useful_iff C.instance B.native D.states D.scope D.instrument).mpr checked

theorem useful_iff_validated :
    Claims (NativeTheoryJudgment.context C.instance B.native D.states D.instrument)
      D.scope B.native.transition (NativeTheoryJudgment.nativeInstrument B.native D.instrument)
      .useful PaperClaimStatus.accepted ↔ C.Validated D :=
  native_useful_iff C.instance B.native D.states D.scope D.instrument

/-- No I0 permission for an unrelated selected promotion is an extra premise. -/
theorem validated_lower_answer (checked : C.Validated D) :
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer C.answer) PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked.1
  exact (NativeLowerProfile.native_answer_iff F Γ₀ C.answer).mpr
    ((accepted_answer_iff F Γ₀ B.coherent C.answer).mp W.resolution)

/-- The six source clauses use the same complete lower profile, bridge and answer. -/
theorem validated_soundness (checked : C.Validated D) :
    NativeLowerProfile.saturated F ∧
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer C.answer) PaperClaimStatus.accepted ∧
    Strict (fun s => B.native.transition.lower.lens (B.native.lowerState s))
      (fun s => B.native.transition.promoted.lens (B.native.promotedState s)) ∧
    (¬ B.bridge.lowerRepresentable C.promoted) ∧
    B.bridge.returns C.typing.decodedExpression C.answer ∧
    B.bridge.AuditPasses C.promoted C.answer ∧
    F.data.nonclaims F.problem C.answer := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked.1
  refine ⟨W.saturation, validated_lower_answer C D checked,
    (strict_interfaces_iff B.native).mpr W.strictness, W.nonDescent, ?_, W.audit,
    W.resolution.2.2.2.2⟩
  rw [C.typing.decoded_expression]
  exact W.auditedDescent.1

theorem all_original_candidates_excluded (checked : C.Validated D)
    (s : F.data.Candidate F.problem) :
    ¬ Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.candidate s) PaperClaimStatus.accepted :=
  NativeLowerProfile.saturation_blocks_candidate F Γ₀ (validated_soundness C D checked).1 s

theorem no_interface_factor (checked : C.Validated D) :
    ¬ ∃ lower : B.bridge.Old → B.bridge.New,
      ∀ s, B.bridge.newView s = lower (B.bridge.oldView s) := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked.1
  exact W.strictness.noFactor

theorem suppressed_answer_has_actual_return (checked : C.Validated D)
    (hidden : F.vis (.answer C.answer) ≠ .visible) :
    ∃ b ∈ Γ₀.bridges, F.instrument.bridgePolicy b ∧
      F.bridgeReturns b C.answer ∧ F.auditPolicy (.answer C.answer) :=
  NativeLowerProfile.bridged_answer_has_return F Γ₀ C.answer hidden
    ((NativeLowerProfile.native_answer_iff F Γ₀ C.answer).mp (validated_lower_answer C D checked))

theorem wrong_lower_theory_impossible (different : B.native.transition.lower ≠ F.theory) : False :=
  different B.lowerTheory

theorem missing_submission_blocks (missing : ¬ C.submission.Validated) : ¬ C.Validated D :=
  fun checked => missing checked.1

theorem empty_comparison_ledger_blocks (empty : D.states = []) : ¬ C.Validated D := by
  intro checked
  obtain ⟨_, member, _⟩ := checked.2.2.2
  rw [empty] at member
  cases member

theorem actual_lower_rejection_blocks (rejected : ¬ NativeLowerProfile.acceptedAnswer F Γ₀ C.answer) :
    ¬ C.Validated D :=
  fun checked => rejected ((NativeLowerProfile.native_answer_iff F Γ₀ C.answer).mp
    (validated_lower_answer C D checked))

/-- Install an existing numerical instance on its complete native lower tuple. -/
def numericLower (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) : NativeLowerProfile.Profile :=
  NativeLowerProfile.numericProfile C.profile C.problem R.transition.lower carrier

def numericBridge (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) :
    RepresentationContext (numericProblem (numericLower C R carrier) (NativeLowerProfile.emptyScope _)) () :=
  ProfileTransfer.reprofile C.bridge
    (numericProblem (numericLower C R carrier) (NativeLowerProfile.emptyScope _)) () id

def numericPackage (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) :
    Package (numericLower C R carrier) (NativeLowerProfile.emptyScope _) E where
  coherent := NativeLowerProfile.numeric_coherence C.profile C.problem R.transition.lower carrier
  bridge := numericBridge C R carrier
  native := {
    transition := R.transition
    lowerState := R.lowerState
    promotedState := R.promotedState
    lowerRead := R.lowerRead
    promotedRead := R.promotedRead
    lowerCommutes := R.lowerCommutes
    promotedCommutes := R.promotedCommutes }
  lowerTheory := rfl

theorem numeric_answer_iff (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) (a : Ans0 C.profile C.problem) :
    ProfileAcceptedAnswer (numericProblem (numericLower C R carrier) (NativeLowerProfile.emptyScope _)) () a ↔
      ProfileAcceptedAnswer C.profile C.problem a :=
  (accepted_answer_iff _ _ (numericPackage C R carrier).coherent a).trans
    (NativeLowerProfile.numeric_answer_iff C.profile C.problem R.transition.lower carrier a)

theorem numeric_field_iff (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) (field : CertificateField) :
    (numericBridge C R carrier).FieldPasses C.promoted C.answer field ↔ C.bridge.FieldPasses C.promoted C.answer field := by
  cases field with
  | saturation => exact Iff.rfl
  | strictness => exact Iff.rfl
  | nonDescent => exact Iff.rfl
  | descent =>
    change (C.bridge.returns (C.bridge.expression C.promoted) C.answer ∧
      ProfileAcceptedAnswer (numericProblem (numericLower C R carrier) (NativeLowerProfile.emptyScope _)) () C.answer ∧
        C.bridge.AuditPasses C.promoted C.answer) ↔ _
    rw [numeric_answer_iff C R carrier C.answer]
    rfl
  | resolution => exact numeric_answer_iff C R carrier C.answer
  | audit => exact Iff.rfl

/-- Map submitted fields, preserving absence and presence exactly. -/
def numericSubmission (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) :
    SubmittedCertificate (numericBridge C R carrier) C.promoted C.answer where
  evidence field := (C.submission.evidence field).map
    (fun proof => ⟨(numeric_field_iff C R carrier field).mpr proof.down⟩)

def numericRaw (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) : Raw (numericPackage C R carrier) where
  promoted := C.promoted
  answer := C.answer
  typing := ⟨C.typing.interpretation, C.typing.structureEquiv, C.typing.expressionEquiv,
    C.typing.selected, C.typing.roles⟩
  submission := numericSubmission C R carrier

theorem numeric_evidence_presence (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) (field : CertificateField) :
    ((numericRaw C R carrier).submission.evidence field).isSome = (C.submission.evidence field).isSome := by
  simp [numericRaw, numericSubmission]

theorem numeric_submission_validation_iff (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier) :
    (numericRaw C R carrier).submission.Validated ↔ C.Validated := by
  unfold SubmittedCertificate.Validated RawInstance.Validated
  simp only [numeric_evidence_presence]
  rfl

/-- The complete original declared IB policies and visibility records are retained. -/
def numericDeclaration (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier)
    (states : List C.bridge.State) (Γ : DeclaredInstrumentJudgment.Scope C.bridge)
    (I : DeclaredInstrumentJudgment.InstrumentFor C.bridge) : Declaration (numericPackage C R carrier) where
  states := states
  scope := ⟨Γ.ledger, Γ.visibilityBridges, Γ.bridgesRecord⟩
  instrument := ⟨I.vis, I.theta, I.bridgePolicy, I.auditPolicy, I.sourcePolicy, I.nonclaimRegister⟩

theorem numeric_validation_iff (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier)
    (states : List C.bridge.State) (Γ : DeclaredInstrumentJudgment.Scope C.bridge)
    (I : DeclaredInstrumentJudgment.InstrumentFor C.bridge) :
    (numericRaw C R carrier).Validated (numericDeclaration C R carrier states Γ I) ↔
      C.Validated ∧ instrumentReady C Γ I ∧ R.packageAudits states ∧ comparisonsDeclared C states := by
  change ((numericRaw C R carrier).submission.Validated ∧ instrumentReady C Γ I ∧
    R.packageAudits states ∧ comparisonsDeclared C states) ↔ _
  rw [numeric_submission_validation_iff]

theorem numeric_useful_preserved (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier)
    (states : List C.bridge.State) (Γ : DeclaredInstrumentJudgment.Scope C.bridge)
    (I : DeclaredInstrumentJudgment.InstrumentFor C.bridge) :
    (numericRaw C R carrier).Validated (numericDeclaration C R carrier states Γ I) ↔
      Claims (NativeTheoryJudgment.context C R states I) Γ R.transition
        (NativeTheoryJudgment.nativeInstrument R I) .useful PaperClaimStatus.accepted :=
  (numeric_validation_iff C R carrier states Γ I).trans (native_useful_iff C R states Γ I).symm

end SixBirdsSAU.Framework.NativePromotionBridge

end
