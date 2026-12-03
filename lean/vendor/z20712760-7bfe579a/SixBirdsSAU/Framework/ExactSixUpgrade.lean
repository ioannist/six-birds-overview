import SixBirdsSAU.Framework.NativePromotionBridge

/-!
Conditional exact-six assembly on the unchanged complete native package.
The declared interpretation supplies the original role meanings; their truth,
projection records, activation and original instrument checks remain explicit.
Six channel names alone do not establish six active projections.
-/
noncomputable section
namespace SixBirdsSAU.Framework.ExactSixUpgrade
open NativePromotionBridge SixBirds
universe u
variable {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
  {E : SignatureSyntax.ErasedProfile} {B : Package F Γ₀ E}

/-- An interpretation of the source's scoped role witness types and tests.
The interpretation is structural input, not a derived source recognition rule.
Its claim and sources use the original bridge's exact carriers. -/
structure Interpretation (C : Raw B) where
  Witness : Role → Type u
  aligned : ∀ role, Witness role → Prop
  claim : ∀ role, Witness role → InstrumentLicensing.Claim B.bridge.Claim
  level : ∀ role, Witness role → Level
  sources : ∀ role, Witness role → Set B.bridge.Source

variable {C : Raw B} (I : Interpretation C)

/-- Canonical FATCD projections retain the actual attachment, threshold,
witness, audit, collapse, lift, forget and nonclaim records. Additional level
and visibility records must occur in this same description and target the
actual projection cluster. No unrelated upgrade proposition is stored. -/
structure Slot (host : FATCD) (role : Role) where
  witness : I.Witness role
  projection : DerivedRoleProjection host role
  levelRecord : Annotation
  levelMember : levelRecord ∈ host.desc.annotations
  levelKind : levelRecord.kind = .level
  levelTarget : ∃ r ∈ projection.attachment.cluster, levelRecord.target = r.ident
  visibilityRecord : Annotation
  visibilityMember : visibilityRecord ∈ host.desc.annotations
  visibilityKind : visibilityRecord.kind = .visibility
  visibilityTarget : ∃ r ∈ projection.attachment.cluster, visibilityRecord.target = r.ident

def Slot.Checks {host : FATCD} {role : Role} (slot : Slot I host role)
    (D : Declaration B) : Prop :=
  I.aligned role slot.witness ∧
  slot.projection.attachment.level = I.level role slot.witness ∧
  D.instrument.Checks C.promoted D.scope (I.claim role slot.witness) ∧
  (∀ source ∈ I.sources role slot.witness, B.bridge.declaredSources source) ∧
  (∀ source ∈ I.sources role slot.witness, B.bridge.usedSources C.promoted C.answer source) ∧
  (D.instrument.vis (I.claim role slot.witness) = .visible ∨
    D.scope.Bridged D.instrument (I.claim role slot.witness))

/-- A bridge's additional inherited record. Original native data and submitted
fields remain in C; extending the record does not change them or their policies.
Partial slots and the actual declared statuses are retained before validation. -/
structure Ledger where
  host : FATCD
  decomposition : DecompositionRecord host
  slots : ∀ role, Option (Slot I host role)

variable {I} (L : Ledger I)

def Ledger.Checks (D : Declaration B) (role : Role) : Prop :=
  ∃ slot, L.slots role = some slot ∧
    L.decomposition.status role = .activeProjection ∧ Slot.Checks I slot D

/-- The output type is fixed by the exact original raw record, declaration,
interpretation and inherited ledger. Ordinary certificate fields are the actual
same-data fields; every selected projection comes from this ledger. -/
structure Certificate (D : Declaration B) where
  ordinary : RepresentationProofPackage B.bridge C.promoted C.answer
  decompositionWellFormed : WellFormedDecomposition L.decomposition
  active : SixActiveProjections L.decomposition
  selected : ∀ role, Slot I L.host role
  selectedFromLedger : ∀ role, L.slots role = some (selected role)
  checked : ∀ role, Slot.Checks I (selected role) D

/-- Native submission and complete package/instrument validation are additional
to mathematical certification. Missing submitted evidence does not refute the
ordinary mathematical fields or the interpreted role witnesses. -/
structure NativeCertificate (D : Declaration B) extends Certificate L D where
  nativeValidation : C.Validated D

/-- The source upgrade has explicit additional active, aligned witness
hypotheses. It does not derive activation from scoped_exact_six. -/
theorem exact_six_upgrade (D : Declaration B)
    (ordinary : RepresentationProofPackage B.bridge C.promoted C.answer)
    (wellFormed : WellFormedDecomposition L.decomposition)
    (roles : ∀ role, L.Checks D role) : Nonempty (Certificate L D) := by
  let selected := fun role => Classical.choose (roles role)
  have selectedLaw := fun role => Classical.choose_spec (roles role)
  exact ⟨{ ordinary := ordinary
           decompositionWellFormed := wellFormed
           active := fun role => (selectedLaw role).2.1
           selected := selected
           selectedFromLedger := fun role => (selectedLaw role).1
           checked := fun role => (selectedLaw role).2.2 }⟩

theorem native_exact_six_upgrade (D : Declaration B) (validated : C.Validated D)
    (wellFormed : WellFormedDecomposition L.decomposition)
    (roles : ∀ role, L.Checks D role) : Nonempty (NativeCertificate L D) := by
  obtain ⟨ordinary⟩ := submitted_validated_implies_certificate _ _ _ C.submission validated.1
  obtain ⟨cert⟩ := exact_six_upgrade L D ordinary wellFormed roles
  exact ⟨{ cert with nativeValidation := validated }⟩

theorem certificate_iff (D : Declaration B) :
    Nonempty (Certificate L D) ↔ RepresentationSAU B.bridge C.promoted C.answer ∧
      WellFormedDecomposition L.decomposition ∧ ∀ role, L.Checks D role := by
  constructor
  · rintro ⟨cert⟩
    exact ⟨⟨cert.ordinary⟩, cert.decompositionWellFormed,
      fun role => ⟨cert.selected role, cert.selectedFromLedger role, cert.active role, cert.checked role⟩⟩
  · rintro ⟨⟨ordinary⟩, wellFormed, roles⟩
    exact exact_six_upgrade L D ordinary wellFormed roles

theorem native_certificate_iff (D : Declaration B) :
    Nonempty (NativeCertificate L D) ↔ C.Validated D ∧
      WellFormedDecomposition L.decomposition ∧ ∀ role, L.Checks D role := by
  constructor
  · rintro ⟨cert⟩
    exact ⟨cert.nativeValidation, cert.decompositionWellFormed,
      fun role => ⟨cert.selected role, cert.selectedFromLedger role, cert.active role, cert.checked role⟩⟩
  · rintro ⟨validated, wellFormed, roles⟩
    exact native_exact_six_upgrade L D validated wellFormed roles

theorem original_native_landing (D : Declaration B) (cert : NativeCertificate L D) :
    Claims (NativeTheoryJudgment.context C.instance B.native D.states D.instrument)
      D.scope B.native.transition (NativeTheoryJudgment.nativeInstrument B.native D.instrument)
      .useful PaperClaimStatus.accepted ∧
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer C.answer) PaperClaimStatus.accepted ∧
    ∀ candidate : F.data.Candidate F.problem,
      ¬ Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
        (.candidate candidate) PaperClaimStatus.accepted :=
  ⟨validated_useful C D cert.nativeValidation, validated_lower_answer C D cert.nativeValidation,
    all_original_candidates_excluded C D cert.nativeValidation⟩

theorem inactive_blocks (D : Declaration B) (role : Role)
    (inactive : L.decomposition.status role ≠ .activeProjection) :
    ¬ Nonempty (Certificate L D) := by
  rintro ⟨cert⟩
  exact inactive (cert.active role)

theorem missing_slot_blocks (D : Declaration B) (role : Role)
    (missing : L.slots role = none) : ¬ Nonempty (Certificate L D) := by
  rintro ⟨cert⟩
  have present := cert.selectedFromLedger role
  rw [missing] at present
  cases present

theorem failed_slot_check_blocks (D : Declaration B) (role : Role)
    (failure : ∀ slot, L.slots role = some slot → ¬ Slot.Checks I slot D) :
    ¬ Nonempty (Certificate L D) := by
  rintro ⟨cert⟩
  exact failure (cert.selected role) (cert.selectedFromLedger role) (cert.checked role)

theorem missing_submission_blocks (D : Declaration B) (missing : ¬ C.submission.Validated) :
    ¬ Nonempty (NativeCertificate L D) := by
  rintro ⟨cert⟩
  exact missing cert.nativeValidation.1

/-- The inherited description and slot payloads stay fixed; only the declared
decomposition is changed to the canonical absent-channel control. -/
def Ledger.absent : Ledger I :=
  { L with decomposition := defaultDecomposition L.host }

theorem six_channels_do_not_supply_activation :
    WellFormedDecomposition L.absent.decomposition ∧ SixChannels L.absent.decomposition ∧
      ¬ SixActiveProjections L.absent.decomposition := by
  refine ⟨defaultDecomposition_wellFormed L.host, rfl, ?_⟩
  intro active
  have wrong := active .P1
  cases wrong

theorem absent_blocks_upgrade (D : Declaration B) : ¬ Nonempty (Certificate L.absent D) := by
  apply inactive_blocks _ D .P1
  intro wrong
  cases wrong

end SixBirdsSAU.Framework.ExactSixUpgrade
end
