import SixBirdsSAU.Framework.AuditedErasure
import SixBirdsSAU.Framework.LensDistinctions

/-!
Actual native theory packages are linked to the bridge interfaces by checked
lens diagrams. The declared completion/audit functionals are checked on a
finite ledger of compared states. A usefulness judgment requires that ledger
to contain an actual strictness witness pair. Neither package existence nor its name
supplies a proof field or passes an instrument policy.

The resulting judgment uses native TheoryPackage and Instrument values. It is
a declared mathematical semantics, not acceptance by an arbitrary external
relation. The optional source recognition contract remains separate.
-/
namespace SixBirdsSAU.Framework.NativeTheoryJudgment
open AuditedErasure DeclaredInstrumentJudgment

structure Transition where
  lower : TheoryPackage
  promoted : TheoryPackage

structure InterfaceRealization {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) where
  transition : Transition
  lowerState : B.State → transition.lower.Carrier
  promotedState : B.State → transition.promoted.Carrier
  lowerRead : transition.lower.Observation ≃ B.Old
  promotedRead : transition.promoted.Observation ≃ B.New
  lowerCommutes : ∀ s, lowerRead (transition.lower.lens (lowerState s)) = B.oldView s
  promotedCommutes : ∀ s, promotedRead (transition.promoted.lens (promotedState s)) = B.newView s

variable {P : LowerProblemProfile} {p : P.Problem}
variable {B : RepresentationContext P p}

def InterfaceRealization.packageAudits (R : InterfaceRealization B) (states : List B.State) : Prop :=
  ∀ s ∈ states,
    R.transition.lower.auditFunctional (R.transition.lower.completion (R.lowerState s)) ∧
    R.transition.promoted.auditFunctional (R.transition.promoted.completion (R.promotedState s))

def nativeInstrument (R : InterfaceRealization B) (I : InstrumentFor B) : Instrument := by
  -- The witness fixes the native package universes.
  let TheoryType : Type _ := Transition
  have _selected : TheoryType := R.transition
  exact {
  Theory := TheoryType
  Claim := InstrumentLicensing.Claim B.Claim
  Bridge := B.Structure
  vis := I.vis
  theta := I.theta
  bridgePolicy := I.bridgePolicy
  auditPolicy := I.auditPolicy
  sourcePolicy := I.sourcePolicy
  nonclaimRegister := I.nonclaimRegister }

variable {E : SignatureSyntax.ErasedProfile}

def instrumentReady (C : RawInstance E) (scope : Scope C.bridge) (I : InstrumentFor C.bridge) : Prop :=
  (∀ field, field ∈ scope.ledger.fields ∧ I.Checks C.promoted scope (.field field)) ∧
    I.Checks C.promoted scope .useful

/-- The package audit ledger contains an actual source strictness witness pair. -/
def comparisonsDeclared (C : RawInstance E) (states : List C.bridge.State) : Prop :=
  ∃ x ∈ states, ∃ y ∈ states,
    C.bridge.oldView x = C.bridge.oldView y ∧ C.bridge.newView x ≠ C.bridge.newView y

theorem complete_ledger_comparisons (C : RawInstance E) (checked : C.Validated)
    (states : List C.bridge.State) (complete : ∀ s, s ∈ states) : comparisonsDeclared C states := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked
  obtain ⟨x, y, same, different⟩ := W.strictness
  exact ⟨x, complete x, y, complete y, same, different⟩

theorem finite_comparison_ledger_exists (C : RawInstance E) (checked : C.Validated) :
    ∃ states : List C.bridge.State, comparisonsDeclared C states := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked
  obtain ⟨x, y, same, different⟩ := W.strictness
  exact ⟨[x, y], x, by simp, y, by simp, same, different⟩

def context (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (I : InstrumentFor C.bridge) : ClaimContext := by
  let TheoryType : Type _ := Transition
  have _selected : TheoryType := R.transition
  let InstrumentType : Type _ := Instrument
  have _declared : InstrumentType := nativeInstrument R I
  exact {
  Gamma := Scope C.bridge
  Theory := TheoryType
  Instrument := InstrumentType
  Claim := InstrumentLicensing.Claim C.bridge.Claim
  accepts scope theory instrument claim :=
    theory = R.transition ∧ instrument = nativeInstrument R I ∧ R.packageAudits states ∧
    (match claim with
      | .field field => (C.submission.evidence field).isSome = true
      | .useful => C.Validated ∧ comparisonsDeclared C states
      | .lower _ => (C.submission.evidence .audit).isSome = true) ∧
    DeclaredInstrumentJudgment.accepted C.bridge C.promoted C.answer scope I claim }

theorem native_useful_iff (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (scope : Scope C.bridge) (I : InstrumentFor C.bridge) :
    Claims (context C R states I) scope R.transition (nativeInstrument R I) .useful
      PaperClaimStatus.accepted ↔ C.Validated ∧ instrumentReady C scope I ∧
        R.packageAudits states ∧ comparisonsDeclared C states := by
  constructor
  · intro licensed
    refine ⟨licensed.1.2.2.2.1.1, ⟨?_, licensed.1.2.2.2.2.2⟩,
      licensed.1.2.2.1, licensed.1.2.2.2.1.2⟩
    intro field
    exact ⟨(licensed.1.2.2.2.2.1 field).1, (licensed.1.2.2.2.2.1 field).2.2⟩
  · rintro ⟨checked, policies, audits, comparisons⟩
    have truth := submitted_validated_implies_fields _ _ _ C.submission checked
    refine ⟨⟨rfl, rfl, audits, ⟨checked, comparisons⟩, ?_, policies.2⟩, rfl⟩
    intro field
    exact ⟨(policies.1 field).1, truth field, (policies.1 field).2⟩



variable (R : InterfaceRealization B)

theorem lower_interface_eq_iff (x y : B.State) :
    R.transition.lower.lens (R.lowerState x) = R.transition.lower.lens (R.lowerState y) ↔
      B.oldView x = B.oldView y := by
  rw [← R.lowerRead.apply_eq_iff_eq, R.lowerCommutes, R.lowerCommutes]

theorem promoted_interface_eq_iff (x y : B.State) :
    R.transition.promoted.lens (R.promotedState x) =
      R.transition.promoted.lens (R.promotedState y) ↔ B.newView x = B.newView y := by
  rw [← R.promotedRead.apply_eq_iff_eq, R.promotedCommutes, R.promotedCommutes]

theorem strict_interfaces_iff :
    Strict (fun s => R.transition.lower.lens (R.lowerState s))
      (fun s => R.transition.promoted.lens (R.promotedState s)) ↔ Strict B.oldView B.newView := by
  constructor
  · rintro ⟨x, y, same, different⟩
    exact ⟨x, y, (lower_interface_eq_iff R x y).mp same,
      fun equal => different ((promoted_interface_eq_iff R x y).mpr equal)⟩
  · rintro ⟨x, y, same, different⟩
    exact ⟨x, y, (lower_interface_eq_iff R x y).mpr same,
      fun equal => different ((promoted_interface_eq_iff R x y).mp equal)⟩

theorem declared_lower_distinction_factors (distinction : R.transition.lower.Carrier → Prop)
    (declared : R.transition.lower.expressiveContent distinction) :
    ∃ visible : B.Old → Prop, ∀ s, distinction (R.lowerState s) ↔ visible (B.oldView s) := by
  obtain ⟨visible, reads⟩ := R.transition.lower.expressiveSound distinction declared
  refine ⟨fun old => visible (R.lowerRead.symm old), ?_⟩
  intro s
  change distinction (R.lowerState s) ↔ visible (R.lowerRead.symm (B.oldView s))
  rw [← R.lowerCommutes, R.lowerRead.symm_apply_apply]
  exact reads _

theorem split_lower_distinction_excluded (distinction : R.transition.lower.Carrier → Prop)
    (x y : B.State) (same : B.oldView x = B.oldView y)
    (yes : distinction (R.lowerState x)) (no : ¬ distinction (R.lowerState y)) :
    ¬ R.transition.lower.expressiveContent distinction := by
  intro declared
  obtain ⟨visible, reads⟩ := declared_lower_distinction_factors R distinction declared
  exact no ((reads y).mpr (same ▸ (reads x).mp yes))

theorem native_instrument_policies (I : InstrumentFor B) :
    (nativeInstrument R I).vis = I.vis ∧ (nativeInstrument R I).theta = I.theta ∧
    (nativeInstrument R I).bridgePolicy = I.bridgePolicy ∧
    (nativeInstrument R I).auditPolicy = I.auditPolicy ∧
    (nativeInstrument R I).sourcePolicy = I.sourcePolicy ∧
    (nativeInstrument R I).nonclaimRegister = I.nonclaimRegister :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem registered_ready (C : RawInstance E) (checked : C.Validated) :
    instrumentReady C (certificateScope C.bridge C.promoted C.answer)
      (canonicalInstrument C.bridge C.promoted C.answer) := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked
  have truth := RepresentationProofPackage.allFieldsPass _ _ _ W
  refine ⟨?_, (canonical_useful_checks_iff _ _ _ _).mpr ⟨truth, W.audit⟩⟩
  intro field
  exact ⟨InstrumentLicensing.every_field_declared field,
    (canonical_field_checks_iff _ _ _ _ field).mpr ⟨truth field, W.audit⟩⟩

theorem registered_native_iff (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) :
    Claims (context C R states (canonicalInstrument C.bridge C.promoted C.answer))
      (certificateScope C.bridge C.promoted C.answer) R.transition
      (nativeInstrument R (canonicalInstrument C.bridge C.promoted C.answer))
      .useful PaperClaimStatus.accepted ↔ C.Validated ∧ R.packageAudits states ∧ comparisonsDeclared C states := by
  rw [native_useful_iff]
  exact ⟨fun checked => ⟨checked.1, checked.2.2⟩,
    fun checked => ⟨checked.1, registered_ready C checked.1, checked.2⟩⟩

theorem native_soundness (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (scope : Scope C.bridge) (I : InstrumentFor C.bridge)
    (licensed : Claims (context C R states I) scope R.transition (nativeInstrument R I)
      .useful PaperClaimStatus.accepted) :
    C.Validated ∧ RepresentationSAU C.bridge C.promoted C.answer ∧
    R.packageAudits states ∧
    Strict (fun s => R.transition.lower.lens (R.lowerState s))
      (fun s => R.transition.promoted.lens (R.promotedState s)) ∧
    C.bridge.returns C.typing.decodedExpression C.answer ∧
    C.profile.lowerNonclaims C.problem C.answer ∧
    NoOverreading C.bridge.permitted (C.bridge.claimed C.promoted C.answer) := by
  have checked := (native_useful_iff C R states scope I).mp licensed
  have certificate := submitted_validated_implies_certificate _ _ _ C.submission checked.1
  obtain ⟨W⟩ := certificate
  refine ⟨checked.1, ⟨W⟩, checked.2.2.1, (strict_interfaces_iff R).mpr W.strictness, ?_,
    W.resolution.2.2.2.2, W.audit.2.2.2.2⟩
  rw [C.typing.decoded_expression]
  exact W.auditedDescent.1

theorem wrong_theory_rejected (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (scope : Scope C.bridge) (I : InstrumentFor C.bridge)
    (other : Transition) (different : other ≠ R.transition) (claim : InstrumentLicensing.Claim C.bridge.Claim) :
    ¬ Claims (context C R states I) scope other (nativeInstrument R I) claim
      PaperClaimStatus.accepted :=
  fun licensed => different licensed.1.1

theorem wrong_instrument_rejected (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (scope : Scope C.bridge) (I : InstrumentFor C.bridge)
    (other : Instrument) (different : other ≠ nativeInstrument R I)
    (claim : InstrumentLicensing.Claim C.bridge.Claim) :
    ¬ Claims (context C R states I) scope R.transition other claim PaperClaimStatus.accepted :=
  fun licensed => different licensed.1.2.1

theorem failed_package_audit_blocks (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (scope : Scope C.bridge) (I : InstrumentFor C.bridge)
    (failure : ¬ R.packageAudits states) :
    ¬ Claims (context C R states I) scope R.transition (nativeInstrument R I)
      .useful PaperClaimStatus.accepted :=
  fun licensed => failure licensed.1.2.2.1

theorem missing_submission_blocks (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (states : List C.bridge.State) (scope : Scope C.bridge) (I : InstrumentFor C.bridge)
    (missing : ¬ C.Validated) :
    ¬ Claims (context C R states I) scope R.transition (nativeInstrument R I)
      .useful PaperClaimStatus.accepted :=
  fun licensed => missing licensed.1.2.2.2.1.1

theorem empty_comparison_ledger_blocks (C : RawInstance E) (R : InterfaceRealization C.bridge)
    (scope : Scope C.bridge) (I : InstrumentFor C.bridge) :
    ¬ Claims (context C R [] I) scope R.transition (nativeInstrument R I)
      .useful PaperClaimStatus.accepted := by
  intro licensed
  obtain ⟨x, member, _⟩ := (native_useful_iff C R [] scope I).mp licensed |>.2.2.2
  cases member

/-- A source guides the target; only target evidence and policies license it. -/
theorem target_native_license {F : SignatureSyntax.ErasedProfile}
    (_source : RawInstance F) (target : RawInstance E)
    (R : InterfaceRealization target.bridge) (states : List target.bridge.State)
    (scope : Scope target.bridge) (I : InstrumentFor target.bridge)
    (checked : target.Validated) (policies : instrumentReady target scope I)
    (audits : R.packageAudits states) (comparisons : comparisonsDeclared target states) :
    Claims (context target R states I) scope R.transition (nativeInstrument R I)
      .useful PaperClaimStatus.accepted :=
  (native_useful_iff target R states scope I).mpr ⟨checked, policies, audits, comparisons⟩

end SixBirdsSAU.Framework.NativeTheoryJudgment
