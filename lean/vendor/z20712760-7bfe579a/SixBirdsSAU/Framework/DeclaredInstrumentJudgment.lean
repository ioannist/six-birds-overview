import SixBirdsSAU.Framework.InstrumentLicensing
import SixBirdsSAU.Framework.SubmittedCertificate
import SixBirdsSAU.Framework.VisibilityAudit

/-!
The source instrument's six policies, instantiated on the actual bridge claims
and structures. Mathematical field truth is checked independently of a policy's
threshold predicate. A declared visibility bridge does not manufacture truth.
The canonical instrument retains the existing mathematical audit/source/nonclaim
policies; its Useful threshold is the six actual certificate predicates.

This provides a concrete instrument-indexed judgment and raw-validation rule.
It does not infer recognition by arbitrary external claim relations or identify
the bridge context with an independently specified source TheoryPackage.
-/
namespace SixBirdsSAU.Framework.DeclaredInstrumentJudgment
open SixBirdsSAU.Framework InstrumentLicensing

variable {P : LowerProblemProfile} {p : P.Problem}

/-- The source instrument fields with claim/bridge carriers fixed by this context. -/
structure InstrumentFor (B : RepresentationContext P p) where
  vis : Claim B.Claim → Visibility
  theta : Claim B.Claim → Prop
  bridgePolicy : B.Structure → Prop
  auditPolicy : Claim B.Claim → Prop
  sourcePolicy : Claim B.Claim → Prop
  nonclaimRegister : Claim B.Claim → Prop

variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

def InstrumentFor.toInstrument {B : RepresentationContext P p} (I : InstrumentFor B) : Instrument where
  Theory := RepresentationContext P p
  Claim := Claim B.Claim
  Bridge := B.Structure
  vis := I.vis
  theta := I.theta
  bridgePolicy := I.bridgePolicy
  auditPolicy := I.auditPolicy
  sourcePolicy := I.sourcePolicy
  nonclaimRegister := I.nonclaimRegister

/-- Finite declared visibility bridges, separate from the submitted proof fields. -/
structure Scope where
  ledger : Ledger B.Claim
  visibilityBridges : List B.Structure
  bridgesRecord : B.Structure → Claim B.Claim → Prop

def Scope.Bridged {B : RepresentationContext P p}
    (Γ : Scope B) (I : InstrumentFor B) (claim : Claim B.Claim) : Prop :=
  ∃ bridge, bridge ∈ Γ.visibilityBridges ∧ I.bridgePolicy bridge ∧ Γ.bridgesRecord bridge claim

/-- The base visibility threshold is precisely no unbridged suppressed use.
Outside/unknown-content restrictions may additionally be imposed by policies. -/
def InstrumentFor.Checks {B : RepresentationContext P p}
    (I : InstrumentFor B) (U : B.Structure) (Γ : Scope B) (claim : Claim B.Claim) : Prop :=
  (I.vis claim ≠ .suppressed ∨ Γ.Bridged I claim) ∧ I.theta claim ∧
    I.bridgePolicy U ∧ I.auditPolicy claim ∧ I.sourcePolicy claim ∧
    ¬ I.nonclaimRegister claim

def accepted (Γ : Scope B) (I : InstrumentFor B) : Claim B.Claim → Prop
  | .field target => target ∈ Γ.ledger.fields ∧ B.FieldPasses U a target ∧ I.Checks U Γ (.field target)
  | .useful => (∀ target, target ∈ Γ.ledger.fields ∧ B.FieldPasses U a target ∧
      I.Checks U Γ (.field target)) ∧ I.Checks U Γ .useful
  | .lower content => Γ.ledger.lowerClaims content ∧ B.available content ∧ B.permitted content ∧
      I.Checks U Γ (.lower content)

def context : ClaimContext where
  Gamma := Scope B
  Theory := RepresentationContext P p
  Instrument := InstrumentFor B
  Claim := Claim B.Claim
  accepts Γ theory I claim := theory = B ∧ accepted B U a Γ I claim

def fieldsAccepted (Γ : Scope B) (I : InstrumentFor B) : Prop :=
  ∀ target, Claims (context B U a) Γ B I (.field target) PaperClaimStatus.accepted

theorem useful_accepted_iff (Γ : Scope B) (I : InstrumentFor B) :
    Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted ↔
      fieldsAccepted B U a Γ I ∧ I.Checks U Γ .useful := by
  constructor
  · rintro ⟨⟨_, checked, conclusion⟩, _⟩
    exact ⟨fun target => ⟨⟨rfl, checked target⟩, rfl⟩, conclusion⟩
  · rintro ⟨checked, conclusion⟩
    exact ⟨⟨rfl, fun target => (checked target).1.2, conclusion⟩, rfl⟩

theorem licensed_soundness (Γ : Scope B) (I : InstrumentFor B)
    (licensed : Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted) :
    RepresentationSAU B U a ∧ ProfileSaturated P p ∧ ProfileAcceptedAnswer P p a ∧
      Strict B.oldView B.newView ∧ (¬ B.lowerRepresentable U) ∧
      B.AuditedReturn U a ∧ B.AuditPasses U a := by
  have truth : B.AllFieldsPass U a := fun target => licensed.1.2.1 target |>.2.1
  exact ⟨(representation_iff_all_fields B U a).mpr truth,
    truth .saturation, truth .resolution, truth .strictness,
    truth .nonDescent, truth .descent, truth .audit⟩

/-- Thresholds check actual field/leaf truth; audits and source declarations
are the same ones used by the mathematical certificate. -/
noncomputable def canonicalInstrument : InstrumentFor B := by
  classical
  exact {
    vis := fun claim => match claim with
      | .field _ => .visible
      | .useful => .visible
      | .lower content => if B.permitted content then .visible else .outside
    theta := fun claim => match claim with
      | .field target => B.FieldPasses U a target
      | .useful => B.AllFieldsPass U a
      | .lower content => B.available content
    bridgePolicy := B.admissible
    auditPolicy := fun _ => B.gate U a = .pass ∧
      NoOverreading B.available (B.claimed U a) ∧ NoOverreading B.permitted (B.claimed U a)
    sourcePolicy := fun _ => NoOverreading B.declaredSources (B.usedSources U a)
    nonclaimRegister := fun claim => match claim with
      | .field _ => False
      | .useful => False
      | .lower content => ¬ B.permitted content }

def certificateScope : Scope B := ⟨certificateLedger B U a, [], fun _ _ => False⟩

theorem canonical_field_checks_iff (Γ : Scope B) (target : CertificateField) :
    (canonicalInstrument B U a).Checks U Γ (.field target) ↔
      B.FieldPasses U a target ∧ B.AuditPasses U a := by
  constructor
  · rintro ⟨_, truth, bridge, ⟨gate, available, permitted⟩, source, _⟩
    exact ⟨truth, bridge, gate, available, source, permitted⟩
  · rintro ⟨truth, bridge, gate, available, source, permitted⟩
    exact ⟨Or.inl (by change Visibility.visible ≠ .suppressed; decide),
      truth, bridge, ⟨gate, available, permitted⟩, source, not_false⟩

theorem canonical_useful_checks_iff (Γ : Scope B) :
    (canonicalInstrument B U a).Checks U Γ .useful ↔
      B.AllFieldsPass U a ∧ B.AuditPasses U a := by
  constructor
  · rintro ⟨_, truth, bridge, ⟨gate, available, permitted⟩, source, _⟩
    exact ⟨truth, bridge, gate, available, source, permitted⟩
  · rintro ⟨truth, bridge, gate, available, source, permitted⟩
    exact ⟨Or.inl (by change Visibility.visible ≠ .suppressed; decide),
      truth, bridge, ⟨gate, available, permitted⟩, source, not_false⟩

theorem canonical_lower_checks_iff (Γ : Scope B) (content : B.Claim) :
    (canonicalInstrument B U a).Checks U Γ (.lower content) ↔
      B.available content ∧ B.permitted content ∧ B.AuditPasses U a := by
  classical
  constructor
  · rintro ⟨_, truth, bridge, ⟨gate, available, permitted⟩, source, allowed⟩
    exact ⟨truth, Classical.byContradiction allowed, bridge, gate, available, source, permitted⟩
  · rintro ⟨truth, allowed, bridge, gate, available, source, permitted⟩
    refine ⟨Or.inl ?_, truth, bridge, ⟨gate, available, permitted⟩, source, ?_⟩
    · simp [canonicalInstrument, allowed]
    · exact fun excluded => excluded allowed

theorem certificate_fields_accepted (W : RepresentationProofPackage B U a) :
    fieldsAccepted B U a (certificateScope B U a) (canonicalInstrument B U a) := by
  intro target
  have truth := (representation_iff_all_fields B U a).mp ⟨W⟩
  exact ⟨⟨rfl, every_field_declared target, truth target,
    (canonical_field_checks_iff B U a _ target).mpr ⟨truth target, W.audit⟩⟩, rfl⟩

theorem certificate_licensed (W : RepresentationProofPackage B U a) :
    Claims (context B U a) (certificateScope B U a) B (canonicalInstrument B U a)
      .useful PaperClaimStatus.accepted :=
  (useful_accepted_iff B U a _ _).mpr ⟨certificate_fields_accepted B U a W,
    (canonical_useful_checks_iff B U a _).mpr
      ⟨(representation_iff_all_fields B U a).mp ⟨W⟩, W.audit⟩⟩

theorem canonical_license_iff_certificate :
    Claims (context B U a) (certificateScope B U a) B (canonicalInstrument B U a)
      .useful PaperClaimStatus.accepted ↔ RepresentationSAU B U a := by
  constructor
  · intro licensed
    exact (licensed_soundness B U a _ _ licensed).1
  · rintro ⟨W⟩
    exact certificate_licensed B U a W

/-- Validation checks submitted proof presence; acceptance additionally follows
through all six actual instrument policies, not merely a metadata permission. -/
theorem validated_submission_licensed (submission : SubmittedCertificate B U a)
    (validated : submission.Validated) :
    Claims (context B U a) (certificateScope B U a) B (canonicalInstrument B U a)
      .useful PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate B U a submission validated
  exact certificate_licensed B U a W

theorem submission_gate_licensed (submission : SubmittedCertificate B U a)
    (passing : submission.validationGate = true) :
    Claims (context B U a) (certificateScope B U a) B (canonicalInstrument B U a)
      .useful PaperClaimStatus.accepted :=
  validated_submission_licensed B U a submission ((validationGate_iff_validated B U a submission).mp passing)

theorem selected_lower_claim_licensed (W : RepresentationProofPackage B U a)
    (content : B.Claim) (used : B.claimed U a content) :
    Claims (context B U a) (certificateScope B U a) B (canonicalInstrument B U a)
      (.lower content) PaperClaimStatus.accepted := by
  have available := W.audit.2.2.1 content used
  have permitted := W.audit.2.2.2.2 content used
  exact ⟨⟨rfl, used, available, permitted,
    (canonical_lower_checks_iff B U a _ content).mpr ⟨available, permitted, W.audit⟩⟩, rfl⟩

/-- Even a forged permissive threshold cannot replace actual field truth. -/
theorem failed_field_blocks (Γ : Scope B) (I : InstrumentFor B) (target : CertificateField)
    (failed : B.Failed U a target) :
    ¬ Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted := by
  intro licensed
  exact failed (licensed.1.2.1 target).2.1

theorem false_lower_claim_rejected (Γ : Scope B) (I : InstrumentFor B)
    (content : B.Claim) (unavailable : ¬ B.available content) :
    ¬ Claims (context B U a) Γ B I (.lower content) PaperClaimStatus.accepted := by
  intro licensed
  exact unavailable licensed.1.2.2.1

theorem unbridged_suppressed_claim_rejected (Γ : Scope B) (I : InstrumentFor B)
    (claim : Claim B.Claim) (suppressed : I.vis claim = .suppressed)
    (unbridged : ¬ Γ.Bridged I claim) : ¬ I.Checks U Γ claim := by
  rintro ⟨visible | bridged, _⟩
  · exact visible suppressed
  · exact unbridged bridged

/-- The actual finite use-set of the six field judgments and their conclusion,
under the source Instrument record rather than a separate permission enum. -/
def usefulnessVisibilityAudit (Γ : Scope B) (I : InstrumentFor B) : VisibilityAudit I.toInstrument where
  useRecords := declaredFields.map Claim.field ++ [.useful]
  visibilityBridges := Γ.visibilityBridges
  bridgesRecord := Γ.bridgesRecord

theorem licensed_visibility_audit (Γ : Scope B) (I : InstrumentFor B)
    (licensed : Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted) :
    (usefulnessVisibilityAudit B Γ I).Passes := by
  apply (overreading_empty_iff_bridged (usefulnessVisibilityAudit B Γ I)).mpr
  intro claim used suppressed
  have checked : I.vis claim ≠ .suppressed ∨ Γ.Bridged I claim := by
    cases claim with
    | field target => exact (licensed.1.2.1 target).2.2.1
    | useful => exact licensed.1.2.2.1
    | lower content => simp [usefulnessVisibilityAudit, declaredFields] at used
  rcases checked with visible | bridged
  · exact False.elim (visible suppressed)
  · exact bridged

/-- Change the actual visibility policy while retaining the original threshold,
bridge, audit, source and nonclaim policies. -/
noncomputable def suppressedUsefulInstrument : InstrumentFor B :=
  { canonicalInstrument B U a with
    vis := fun claim => match claim with
      | .useful => .suppressed
      | _ => (canonicalInstrument B U a).vis claim }

theorem suppressed_fields_accepted (W : RepresentationProofPackage B U a) :
    fieldsAccepted B U a (certificateScope B U a) (suppressedUsefulInstrument B U a) := by
  intro target
  have truth := (representation_iff_all_fields B U a).mp ⟨W⟩
  exact ⟨⟨rfl, every_field_declared target, truth target,
    (canonical_field_checks_iff B U a _ target).mpr ⟨truth target, W.audit⟩⟩, rfl⟩

/-- Six accepted fields do not remove the conclusion's visibility defect. -/
theorem suppressed_useful_unlicensed :
    ¬ Claims (context B U a) (certificateScope B U a) B (suppressedUsefulInstrument B U a)
      .useful PaperClaimStatus.accepted := by
  intro licensed
  have checks := (useful_accepted_iff B U a _ _).mp licensed |>.2
  apply unbridged_suppressed_claim_rejected B U (certificateScope B U a)
    (suppressedUsefulInstrument B U a) .useful rfl ?_ checks
  rintro ⟨bridge, declared, _⟩
  exact List.not_mem_nil declared

/-- The declared bridge must be the actual selected structure and carry its
actual audited return, rather than merely labeling suppressed data admissible. -/
def bridgedScope : Scope B where
  ledger := certificateLedger B U a
  visibilityBridges := [U]
  bridgesRecord bridge claim := bridge = U ∧ claim = .useful ∧ B.AuditedReturn bridge a

theorem actual_return_bridges_useful (W : RepresentationProofPackage B U a) :
    (bridgedScope B U a).Bridged (suppressedUsefulInstrument B U a) .useful :=
  ⟨U, List.mem_cons_self, W.audit.1, rfl, rfl, W.auditedDescent⟩

theorem bridged_certificate_licensed (W : RepresentationProofPackage B U a) :
    Claims (context B U a) (bridgedScope B U a) B (suppressedUsefulInstrument B U a)
      .useful PaperClaimStatus.accepted := by
  have truth := (representation_iff_all_fields B U a).mp ⟨W⟩
  apply (useful_accepted_iff B U a _ _).mpr
  constructor
  · intro target
    exact ⟨⟨rfl, every_field_declared target, truth target,
      (canonical_field_checks_iff B U a _ target).mpr ⟨truth target, W.audit⟩⟩, rfl⟩
  · exact ⟨Or.inr (actual_return_bridges_useful B U a W), truth, W.audit.1,
      ⟨W.audit.2.1, W.audit.2.2.1, W.audit.2.2.2.2⟩, W.audit.2.2.2.1, not_false⟩

/-- Shorthand retaining the complete concrete instrument record. -/
noncomputable def DeclaredLicense : Prop :=
  Claims (context B U a) (certificateScope B U a) B (canonicalInstrument B U a)
    .useful PaperClaimStatus.accepted

end SixBirdsSAU.Framework.DeclaredInstrumentJudgment
