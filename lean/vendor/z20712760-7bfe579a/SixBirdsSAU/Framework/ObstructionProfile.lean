import SixBirdsSAU.Framework.ObstructionInstantiation
import SixBirdsSAU.Framework.NativePromotionBridge

/-!
Selected obstruction profiles retain the original problem, bridge, expression
and answer. The host criterion is a whole-domain mathematical premise, not a
selected nonzero-class assertion. The negative answer must identify the same
selected class, and the original return and audit policies still apply.
-/

namespace SixBirdsSAU.Framework.ObstructionProfile

variable {P : LowerProblemProfile} {p : P.Problem}

structure LedgerData (B : RepresentationContext P p) where
  Ledger : Type u
  zero : Ledger
  classOf : B.Structure → Ledger
  exactIff : ∀ U, classOf U = zero ↔ B.lowerRepresentable U
  read : B.Expression → Ledger
  decode : Ans0 P p → Cand0 P p ⊕ Ledger

def At {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p) : Prop :=
  D.classOf U ≠ D.zero ∧ D.read (B.expression U) = D.classOf U ∧
    D.decode answer = .inr (D.classOf U) ∧ B.AuditedReturn U answer

theorem at_iff_failure {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p) :
    At D U answer ↔ ¬ B.lowerRepresentable U ∧
      D.read (B.expression U) = D.classOf U ∧
      D.decode answer = .inr (D.classOf U) ∧ B.AuditedReturn U answer := by
  exact and_congr (not_congr (D.exactIff U)) Iff.rfl

theorem exact_object_blocks {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p) (exactness : B.lowerRepresentable U) :
    ¬ At D U answer := fun h => h.1 ((D.exactIff U).mpr exactness)

theorem wrong_expression_blocks {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p)
    (different : D.read (B.expression U) ≠ D.classOf U) : ¬ At D U answer :=
  fun h => different h.2.1

theorem positive_answer_blocks {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p) (witness : Cand0 P p)
    (positive : D.decode answer = .inl witness) : ¬ At D U answer := by
  intro h
  have impossible := positive.symm.trans h.2.2.1
  cases impossible

theorem wrong_class_blocks {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p) (other : D.Ledger)
    (decoded : D.decode answer = .inr other) (different : other ≠ D.classOf U) :
    ¬ At D U answer := by
  intro h
  exact different (Sum.inr.inj (decoded.symm.trans h.2.2.1))

theorem failed_audit_blocks {B : RepresentationContext P p} (D : LedgerData B)
    (U : B.Structure) (answer : Ans0 P p) (failed : ¬ B.AuditPasses U answer) :
    ¬ At D U answer := fun h => failed h.2.2.2.2.2

/-- An actual profile supplies non-descent and the original audited return.
Saturation and comparison strictness are still independent obligations. -/
def certificate {B : RepresentationContext P p} {D : LedgerData B}
    {U : B.Structure} {answer : Ans0 P p} (h : At D U answer)
    (saturated : ProfileSaturated P p) (strict : Strict B.oldView B.newView) :
    RepresentationProofPackage B U answer where
  saturation := saturated
  strictness := strict
  nonDescent := (at_iff_failure D U answer).mp h |>.1
  auditedDescent := h.2.2.2
  resolution := h.2.2.2.2.1
  audit := h.2.2.2.2.2

/-- Existing conditional protocols keep their candidate and return
applicability laws visible; the new definition does not invent those laws. -/
def protocolData {B : RepresentationContext P p} {U : B.Structure}
    (C : ObstructionInstantiation.Protocol B U)
    (classOf : B.Structure → C.Ledger)
    (criterion : ∀ V, classOf V = C.zero ↔ B.lowerRepresentable V) : LedgerData B where
  Ledger := C.Ledger
  zero := C.zero
  classOf := classOf
  exactIff := criterion
  read := C.read
  decode := C.decode

/-- For the actually defined host bridge, acceptance establishes its own
gate, claim availability and nonclaim checks. Arbitrary bridges need their
original audit separately. -/
theorem host_accepted_audit (H : ObstructionInstantiation.Host) (datum : H.Datum)
    (answer : H.Answer) (accepted : ProfileAcceptedAnswer H.problem datum answer) :
    (H.bridge datum).AuditPasses datum answer := by
  classical
  have passing := (ObstructionInstantiation.answer_accepted_iff H datum answer).mp accepted
  refine ⟨rfl, ?_, ?_, fun _ _ => True.intro, ?_⟩
  · simp [ObstructionInstantiation.Host.bridge, passing]
  · intro claim selected
    cases decoded : H.decode datum answer with
    | inl witness =>
      simp only [ObstructionInstantiation.Host.bridge,
        ObstructionInstantiation.Host.selectedClaim, decoded] at selected
      change claim = .thisDatumExact at selected
      subst claim
      exact ⟨witness, by simpa only [decoded] using passing.2⟩
    | inr ledger =>
      simp only [ObstructionInstantiation.Host.bridge,
        ObstructionInstantiation.Host.selectedClaim, decoded] at selected
      change claim = .thisDatumNonexact at selected
      subst claim
      have pair : ledger = H.classOf datum ∧ ledger ≠ H.zero := by
        simpa only [decoded] using passing.2
      intro exactness
      exact pair.2 (pair.1.trans ((H.exactIff datum).mpr exactness))
  · intro claim selected
    cases decoded : H.decode datum answer with
    | inl witness =>
      simp only [ObstructionInstantiation.Host.bridge,
        ObstructionInstantiation.Host.selectedClaim, decoded] at selected
      change claim = .thisDatumExact at selected
      subst claim
      change ObstructionInstantiation.Claim.thisDatumExact ≠ .allDataExact
      decide
    | inr ledger =>
      simp only [ObstructionInstantiation.Host.bridge,
        ObstructionInstantiation.Host.selectedClaim, decoded] at selected
      change claim = .thisDatumNonexact at selected
      subst claim
      change ObstructionInstantiation.Claim.thisDatumNonexact ≠ .allDataExact
      decide

/-- Original candidate coupling and accepted negative decoding derive the
profile; no selected nonzero value or final profile is supplied. -/
theorem from_protocol {B : RepresentationContext P p} {U : B.Structure}
    (C : ObstructionInstantiation.Protocol B U) (classOf : B.Structure → C.Ledger)
    (criterion : ∀ V, classOf V = C.zero ↔ B.lowerRepresentable V)
    (selected : classOf U = C.classValue) (answer : Ans0 P p)
    (saturated : ProfileSaturated P p) (accepted : ProfileAcceptedAnswer P p answer)
    (audit : B.AuditPasses U answer) :
    At (protocolData C classOf criterion) U answer := by
  have nonzero : C.classValue ≠ C.zero := by
    intro zero
    obtain ⟨witness, passing⟩ := C.candidateSound (C.exactIff.mp zero)
    exact saturated witness passing
  have decoded : C.decode answer = .inr C.classValue := by
    have licensed := C.accepted answer accepted
    cases branch : C.decode answer with
    | inl witness =>
      exact False.elim (saturated witness (by simpa only [branch] using licensed))
    | inr ledger =>
      have pair : ledger = C.classValue ∧ ledger ≠ C.zero := by
        simpa only [branch] using licensed
      exact congrArg Sum.inr pair.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [protocolData, selected] using nonzero
  · exact C.selectedRead.trans selected.symm
  · simpa only [protocolData, selected] using decoded
  · exact ⟨C.negativeReturn answer C.classValue accepted decoded C.selectedRead nonzero,
      accepted, audit⟩

/-- Complete native lower-profile identity and all submitted checks remain
those of the original package. The negative class interpretation is explicit. -/
theorem native_validated_profile
    {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
    {E : SignatureSyntax.ErasedProfile} {B : NativePromotionBridge.Package F Γ₀ E}
    (C : NativePromotionBridge.Raw B) (declaration : NativePromotionBridge.Declaration B)
    (D : LedgerData B.bridge) (checked : C.Validated declaration)
    (readLaw : D.read (B.bridge.expression C.promoted) = D.classOf C.promoted)
    (negative : D.decode C.answer = .inr (D.classOf C.promoted)) :
    At D C.promoted C.answer ∧
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer C.answer) PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _
    C.submission checked.1
  exact ⟨⟨fun zero => W.nonDescent ((D.exactIff _).mp zero), readLaw, negative,
      W.auditedDescent⟩, NativePromotionBridge.validated_lower_answer C declaration checked⟩

open NativePromotionBridge NativeTheoryJudgment AuditedErasure in
def numericLedgerData {E : SignatureSyntax.ErasedProfile} (C : RawInstance E)
    (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier)
    (D : LedgerData C.bridge) : LedgerData (numericBridge C R carrier) where
  Ledger := D.Ledger
  zero := D.zero
  classOf := D.classOf
  exactIff := D.exactIff
  read := D.read
  decode := D.decode

open NativePromotionBridge NativeTheoryJudgment AuditedErasure in
theorem numeric_profile_iff {E : SignatureSyntax.ErasedProfile} (C : RawInstance E)
    (R : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ R.transition.lower.Carrier)
    (D : LedgerData C.bridge) (U : C.bridge.Structure) (answer : Ans0 C.profile C.problem) :
    At (numericLedgerData C R carrier D) U answer ↔ At D U answer := by
  change (_ ∧ _ ∧ _ ∧ (_ ∧ ProfileAcceptedAnswer (numericProblem
    (numericLower C R carrier) (NativeLowerProfile.emptyScope _)) () answer ∧ _)) ↔ _
  rw [numeric_answer_iff C R carrier answer]
  rfl

end SixBirdsSAU.Framework.ObstructionProfile
