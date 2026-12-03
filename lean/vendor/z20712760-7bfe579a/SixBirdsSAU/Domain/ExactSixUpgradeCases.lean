import SixBirdsSAU.Framework.ExactSixUpgrade
import SixBirdsSAU.Domain.NativePromotionCases

/-!
The original native phase submission inhabits a declared role interpretation.
The six meanings are actual phase, square, comparison, staging, carrier/package
and audit laws. FATCD bookkeeping and role meaning are separate checks.
The inherited ledger adds records without altering either original instrument.
External source recognition is not inferred from this declared interpretation.
-/
noncomputable section
namespace SixBirdsSAU.Domain.ExactSixUpgradeCases
open Framework Framework.NativePromotionBridge Framework.ExactSixUpgrade SixBirds
open ImaginaryDefinitions Cases.Imaginary

abbrev originalRaw := numericRaw NativeTheoryCases.originalInstance
  NativeTheoryCases.imaginaryRealization (Equiv.refl _)
abbrev originalDeclaration := numericDeclaration NativeTheoryCases.originalInstance
  NativeTheoryCases.imaginaryRealization (Equiv.refl _)
  NativeTheoryCases.comparedStates
  (DeclaredInstrumentJudgment.certificateScope LicensedCases.imaginaryContext quarterTurn rootAnswer)
  DeclaredInstrumentCases.imaginaryInstrument

def rawRecords : List RawRecord :=
  [rawRecord 1 .object, rawRecord 2 .relation, rawRecord 3 .map,
   rawRecord 4 .comparison, rawRecord 5 .predicate, rawRecord 6 .path,
   rawRecord 7 .index, rawRecord 8 .transition, rawRecord 9 .refinement,
   rawRecord 10 .event, rawRecord 11 .provenance, rawRecord 12 .replay,
   rawRecord 13 .check]

def description : Description := ⟨rawRecords, baseAnnotations⟩

theorem raw_fields (r : RawRecord) (member : r ∈ rawRecords) :
    r.finiteFields = true ∧ r.refs = [] := by
  simp only [rawRecords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

def host : FATCD where
  desc := description
  finite := ⟨fun r member => (raw_fields r member).1, baseAnnotations_finite⟩
  closed := by
    constructor
    · intro r member ref used
      rw [(raw_fields r member).2] at used
      cases used
    · intro a member
      change a ∈ baseAnnotations at member
      have target : a.target = 1 := by
        simp only [baseAnnotations, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      refine ⟨?_, ?_⟩
      · simp [HasRawId, RawIds, description, rawRecords, rawRecord, target]
      · intro ref used
        simp only [baseAnnotations, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals cases used
  audited := by
    refine ⟨⟨ann .audit 1, ?_, rfl⟩, ⟨ann .claim 1, ?_, rfl⟩, ⟨ann .nonclaim 1, ?_, rfl⟩⟩
    all_goals simp [description, baseAnnotations]

theorem all_role_kinds (role : Role) : RoleKindPresent host.desc role := by
  cases role <;> simp [RoleKindPresent, roleRawKinds, HasRawKind, host, description, rawRecords, rawRecord]

def projection (role : Role) : DerivedRoleProjection host role where
  attachment := {
    cluster := rawRecords
    cluster_nonempty := by simp [rawRecords]
    cluster_from_description := fun _ member => member
    threshold := ann .threshold 1
    threshold_in_description := by simp [host, description, baseAnnotations]
    thresholdIsDeclared := rfl
    thresholdTargetsCluster := ⟨rawRecord 1 .object, by simp [rawRecords], rfl⟩
    witness := ann .witness 1
    witness_in_description := by simp [host, description, baseAnnotations]
    witnessIsDeclared := rfl
    level := .verification
    collapseRecorded := ⟨ann .collapse 1, by simp [host, description, baseAnnotations], rfl⟩
    auditRecorded := host.audited.1 }
  aligned := all_role_kinds role
  collapseCasesRecorded := ⟨ann .collapse 1, by simp [host, description, baseAnnotations], rfl⟩
  lossesAndLiftsRecorded :=
    ⟨⟨ann .lift 1, by simp [host, description, baseAnnotations], rfl⟩,
     ⟨ann .forget 1, by simp [host, description, baseAnnotations], rfl⟩⟩
  nonclaimsPreserved := host.audited.2.2

/-- Scoped finite mathematical meanings, not six status bits. P3 uses the
actual one-step shadow mismatch; P4 uses a genuine section and audited return;
P5 uses the original carrier/package data. No linear-completion proof is
attributed to the original finite-only source ledger. -/
def RoleFact : Role → Prop
  | .P1 => (¬ ∃ lower : RealShadow → RealShadow, ∀ z,
      shadow (quarterTurn z) = lower (shadow z)) ∧
      ∀ z, shadow (quarterTurn (quarterTurn z)) = reversal (shadow z)
  | .P2 => (¬ ∃ H : RealShadow → RealShadow, H ∘ H = reversal) ∧
      ∀ z, shadow (quarterTurn (quarterTurn z)) = reversal (shadow z)
  | .P3 => shadow (phaseEquiv C4.i) = shadow (phaseEquiv C4.negI) ∧
      shadow (quarterTurn (phaseEquiv C4.i)) ≠ shadow (quarterTurn (phaseEquiv C4.negI))
  | .P4 => (∃ lift : RealShadow → Phase, Function.LeftInverse shadow lift) ∧
      (∀ z, shadow (quarterTurn (quarterTurn z)) = reversal (shadow z))
  | .P5 => Nat.card RealShadow = 3 ∧ Nat.card Phase = 4 ∧
      Function.Surjective shadow ∧
      (∀ z : Phase, NativeTheoryCases.promotedPackage.completion z = fourPhaseCarrier)
  | .P6 => NativeTheoryCases.imaginaryRealization.packageAudits NativeTheoryCases.comparedStates ∧
      (¬ ∃ y : RealShadow, (y.val : ℂ) = (phaseEquiv C4.i).val) ∧
      originalRaw.instance.bridge.AuditPasses originalRaw.promoted originalRaw.answer

theorem role_fact (role : Role) : RoleFact role := by
  cases role with
  | P1 => exact ⟨quarter_does_not_descend, square_descends⟩
  | P2 => exact ⟨no_half_step, square_descends⟩
  | P3 =>
    constructor
    · simp only [shadow_conjugacy]; rfl
    · intro equal
      have wrong := congrArg Subtype.val equal
      norm_num [ImaginaryDefinitions.quarterTurn, shadow, phaseEquiv, phaseState, ComplexPhase.phase] at wrong
  | P4 =>
    have lift := shadow_surjective.hasRightInverse
    obtain ⟨lift, law⟩ := lift
    exact ⟨⟨lift, law⟩, square_descends⟩
  | P5 => exact ⟨realShadow_card, phase_card, shadow_surjective, fun _ => rfl⟩
  | P6 => exact ⟨NativeTheoryCases.native_package_audits _, imaginary_not_real_shadow,
      (updateRepresentationCertificate literalCertificate).audit⟩

def fieldFor : Role → CertificateField
  | .P1 => .descent
  | .P2 => .saturation
  | .P3 => .strictness
  | .P4 => .descent
  | .P5 => .nonDescent
  | .P6 => .audit

def interpretation : Interpretation originalRaw where
  Witness := fun role => PLift (RoleFact role)
  aligned := fun role _ => RoleFact role
  claim := fun role _ => .field (fieldFor role)
  level := fun _ _ => .verification
  sources := fun _ _ source => source = .finitePhaseComputation ∨ source = .lowerReversalLaw

def slot (role : Role) : Slot interpretation host role where
  witness := ⟨role_fact role⟩
  projection := projection role
  levelRecord := ann .level 1
  levelMember := by simp [host, description, baseAnnotations]
  levelKind := rfl
  levelTarget := ⟨rawRecord 1 .object, by simp [projection, rawRecords], rfl⟩
  visibilityRecord := ann .visibility 1
  visibilityMember := by simp [host, description, baseAnnotations]
  visibilityKind := rfl
  visibilityTarget := ⟨rawRecord 1 .object, by simp [projection, rawRecords], rfl⟩

def decomposition : DecompositionRecord host where
  status := fun _ => .activeProjection
  classify := classifyResidual
  classifyCovered := classifyResidual_covered
  activeSound := fun role _ => all_role_kinds role
  exactChannels := primitiveRoles_length
  auditCarried := host.audited
  nonclaimsCarried := true

theorem decomposition_well_formed : WellFormedDecomposition decomposition :=
  ⟨rfl, rfl, rfl, classifyResidual_covered, fun role _ => all_role_kinds role⟩

def ledger : Ledger interpretation := ⟨host, decomposition, fun role => some (slot role)⟩

theorem slot_checked (role : Role) : Slot.Checks interpretation (slot role) originalDeclaration := by
  refine ⟨role_fact role, rfl, ?_, ?_, ?_, Or.inl rfl⟩
  · exact (NativeTheoryCases.original_instrument_ready.1 (fieldFor role)).2
  · intro source used
    exact used
  · intro source used
    exact used

theorem scoped_finite_phase_exact_six : Nonempty (NativeCertificate ledger originalDeclaration) :=
  native_exact_six_upgrade ledger originalDeclaration NativePromotionCases.imaginary_validated
    decomposition_well_formed (fun role => ⟨slot role, rfl, rfl, slot_checked role⟩)

theorem original_validation_does_not_activate_default :
    originalRaw.Validated originalDeclaration ∧
    WellFormedDecomposition ledger.absent.decomposition ∧
    SixChannels ledger.absent.decomposition ∧
    ¬ Nonempty (Certificate ledger.absent originalDeclaration) :=
  ⟨NativePromotionCases.imaginary_validated, (six_channels_do_not_supply_activation ledger).1,
    (six_channels_do_not_supply_activation ledger).2.1, absent_blocks_upgrade ledger originalDeclaration⟩

/-- Only the P3 claim selector changes. Mathematical witnesses, record data,
activation, sources and both original instruments retain their exact values. -/
def falseClaimInterpretation : Interpretation originalRaw :=
  { interpretation with claim := fun role witness =>
      if role = .P3 then .lower .quarterDescends else interpretation.claim role witness }

def falseClaimSlot (role : Role) : Slot falseClaimInterpretation host role where
  witness := (slot role).witness
  projection := (slot role).projection
  levelRecord := (slot role).levelRecord
  levelMember := (slot role).levelMember
  levelKind := (slot role).levelKind
  levelTarget := (slot role).levelTarget
  visibilityRecord := (slot role).visibilityRecord
  visibilityMember := (slot role).visibilityMember
  visibilityKind := (slot role).visibilityKind
  visibilityTarget := (slot role).visibilityTarget

def falseClaimLedger : Ledger falseClaimInterpretation :=
  ⟨host, decomposition, fun role => some (falseClaimSlot role)⟩

theorem false_lower_claim_blocks_active_ledger :
    originalRaw.Validated originalDeclaration ∧
    SixActiveProjections falseClaimLedger.decomposition ∧
    (∀ role, RoleFact role) ∧
    ¬ Nonempty (Certificate falseClaimLedger originalDeclaration) := by
  refine ⟨NativePromotionCases.imaginary_validated, fun _ => rfl, role_fact, ?_⟩
  apply failed_slot_check_blocks _ _ .P3
  intro selected same checked
  have selector : selected = falseClaimSlot .P3 := Option.some.inj same.symm
  subst selected
  have threshold := checked.2.2.1.2.1
  change claimMeaning .quarterDescends at threshold
  exact quarter_does_not_descend threshold

def missingRaw :=
  { originalRaw with submission := emptySubmission _ _ _ }

def missingInterpretation : Interpretation missingRaw where
  Witness := interpretation.Witness
  aligned := interpretation.aligned
  claim := interpretation.claim
  level := interpretation.level
  sources := interpretation.sources

def missingSlot (role : Role) : Slot missingInterpretation host role where
  witness := (slot role).witness
  projection := (slot role).projection
  levelRecord := (slot role).levelRecord
  levelMember := (slot role).levelMember
  levelKind := (slot role).levelKind
  levelTarget := (slot role).levelTarget
  visibilityRecord := (slot role).visibilityRecord
  visibilityMember := (slot role).visibilityMember
  visibilityKind := (slot role).visibilityKind
  visibilityTarget := (slot role).visibilityTarget

def missingLedger : Ledger missingInterpretation :=
  ⟨host, decomposition, fun role => some (missingSlot role)⟩

theorem missing_submission_preserves_mathematical_exact_six :
    Nonempty (Certificate missingLedger originalDeclaration) ∧
    ¬ Nonempty (NativeCertificate missingLedger originalDeclaration) := by
  constructor
  · obtain ⟨ordinary⟩ := submitted_validated_implies_certificate _ _ _ originalRaw.submission
      NativePromotionCases.imaginary_validated.1
    exact exact_six_upgrade missingLedger originalDeclaration ordinary decomposition_well_formed
      (fun role => ⟨missingSlot role, rfl, rfl, slot_checked role⟩)
  · apply Framework.ExactSixUpgrade.missing_submission_blocks
    intro validated
    have absent := validated .saturation
    change false = true at absent
    cases absent

end SixBirdsSAU.Domain.ExactSixUpgradeCases
end
