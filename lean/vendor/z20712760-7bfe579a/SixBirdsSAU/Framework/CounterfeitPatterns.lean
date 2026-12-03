import SixBirdsSAU.Framework.DeclaredInstrumentJudgment
import Mathlib.Logic.Equiv.Defs

/-!
The five counterfeit patterns use the actual selected expression, answer,
sources and claim ledger. A raw return can fail resolution; an audited return
already includes it. Literalization uses a suppressed record for the hidden
object itself, with an explicit connection to the declared visibility audit.

All results are logical tests at the declared profile. They neither decide
arbitrary tests nor assert acceptance by an external judgment.
-/
namespace SixBirdsSAU.Framework.CounterfeitPatterns

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

inductive Pattern where
  | ornamental
  | mereNotation
  | irrelevant
  | smuggled
  | literalized
  deriving DecidableEq, Repr

/-- Component laws connect the actual used/available claims to an instrument.
The hidden record is for U itself, rather than the selected returned expression.
No rejection or certificate conclusion is a field of this record. -/
structure LiteralizationLedger where
  instrument : Instrument
  claims : B.Claim ≃ instrument.Claim
  audit : VisibilityAudit instrument
  hiddenRecord : B.Claim
  used : ∀ c, B.claimed U a c ↔ claims c ∈ audit.useRecords
  eligibility : B.Claim → Prop
  available : ∀ c, B.available c ↔ audit.Available (claims c) ∧ eligibility c
  suppressed : instrument.vis (claims hiddenRecord) = .suppressed

/-- The first two displayed source patterns retain raw return separately from
the stronger audited-return field. This makes irrelevant descent nonvacuous. -/
inductive Counterfeit : Pattern → Prop where
  | ornamental (strict : Strict B.oldView B.newView) (hidden : ¬ B.lowerRepresentable U)
      (unreturned : ¬ B.AuditedReturn U a) : Counterfeit .ornamental
  | mereNotation (returned : B.returns (B.expression U) a)
      (noSplit : ¬ Strict B.oldView B.newView) : Counterfeit .mereNotation
  | irrelevant (returned : B.returns (B.expression U) a)
      (unresolved : ¬ ProfileAcceptedAnswer P p a) : Counterfeit .irrelevant
  | smuggled (source : B.Source) (used : B.usedSources U a source)
      (undeclared : ¬ B.declaredSources source) : Counterfeit .smuggled
  | literalized (record : B.Claim) (hidden : ¬ B.lowerRepresentable U)
      (claimed : B.claimed U a record)
      (unavailable : ¬ B.available record) : Counterfeit .literalized

theorem literalization_defect (L : LiteralizationLedger B U a)
    (claimed : B.claimed U a L.hiddenRecord)
    (unbridged : ¬ L.audit.Bridged (L.claims L.hiddenRecord)) :
    L.audit.OverreadingDefect (L.claims L.hiddenRecord) ∧ ¬ B.available L.hiddenRecord := by
  refine ⟨⟨(L.used _).mp claimed, L.suppressed, unbridged⟩, ?_⟩
  intro available
  rcases ((L.available _).mp available).1 with visible | bridged
  · exact visible L.suppressed
  · exact unbridged bridged

theorem literalization_from_unbridged (L : LiteralizationLedger B U a)
    (hidden : ¬ B.lowerRepresentable U) (claimed : B.claimed U a L.hiddenRecord)
    (unbridged : ¬ L.audit.Bridged (L.claims L.hiddenRecord)) :
    Counterfeit B U a .literalized :=
  Counterfeit.literalized L.hiddenRecord hidden claimed
    (literalization_defect B U a L claimed unbridged).2

theorem counterfeit_has_failed_field {tag : Pattern} (bad : Counterfeit B U a tag) :
    ∃ field, B.Failed U a field := by
  cases bad with
  | ornamental _ _ unreturned => exact ⟨.descent, unreturned⟩
  | mereNotation _ noSplit => exact ⟨.strictness, noSplit⟩
  | irrelevant _ unresolved => exact ⟨.resolution, unresolved⟩
  | smuggled source used undeclared =>
    refine ⟨.audit, ?_⟩
    intro checks
    exact undeclared (checks.2.2.2.1 source used)
  | literalized record _ claimed unavailable =>
    refine ⟨.audit, ?_⟩
    intro checks
    exact unavailable (checks.2.2.1 record claimed)

/-- Every counterfeit blocks mathematical certification, every submission and
every scope/instrument in the declared six-policy usefulness judgment. -/
theorem counterfeit_not_certificates {tag : Pattern} (bad : Counterfeit B U a tag) :
    (¬ RepresentationSAU B U a) ∧
    (∀ submission : SubmittedCertificate B U a, ¬ submission.Validated) ∧
    (∀ (Γ : DeclaredInstrumentJudgment.Scope B) (I : DeclaredInstrumentJudgment.InstrumentFor B),
      ¬ Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful
        PaperClaimStatus.accepted) := by
  obtain ⟨field, failed⟩ := counterfeit_has_failed_field B U a bad
  have rejected := representation_failure_blocks B U a field failed
  refine ⟨rejected, ?_, ?_⟩
  · intro submission validated
    exact rejected (submitted_validated_implies_certificate B U a submission validated)
  · intro Γ I
    exact DeclaredInstrumentJudgment.failed_field_blocks B U a Γ I field failed

/-- An additional admissible declared bridge removes this record's overread.
It does not, by itself, establish the other five fields or all other audits. -/
theorem literalization_bridge_repairs_record (L : LiteralizationLedger B U a)
    (bridge : L.instrument.Bridge) (declared : bridge ∈ L.audit.visibilityBridges)
    (admissible : L.instrument.bridgePolicy bridge)
    (returnsRecord : L.audit.bridgesRecord bridge (L.claims L.hiddenRecord)) :
    L.audit.Available (L.claims L.hiddenRecord) ∧
      (L.eligibility L.hiddenRecord → B.available L.hiddenRecord) ∧
      ¬ L.audit.OverreadingDefect (L.claims L.hiddenRecord) := by
  have visible : L.audit.Available (L.claims L.hiddenRecord) :=
    Or.inr ⟨bridge, declared, admissible, returnsRecord⟩
  exact ⟨visible, fun eligible => (L.available _).mpr ⟨visible, eligible⟩,
    declared_admissible_bridge_removes_defect L.audit _ bridge declared admissible returnsRecord⟩

/-- Additional evidence alone cannot repair a false mathematical condition. -/
theorem fixed_profile_failure_cannot_be_repaired (field : CertificateField)
    (failed : B.Failed U a field) (submission : SubmittedCertificate B U a) :
    ¬ submission.Validated := by
  intro validated
  exact failed (submitted_validated_implies_fields B U a submission validated field)

variable {P' : LowerProblemProfile} {p' : P'.Problem}
variable (B' : RepresentationContext P' p') (U' : B'.Structure) (a' : Ans0 P' p')

/-- Across profiles, successful repair changes the truth of every failed field.
Changing the posed problem/profile yields a certificate at that new index. -/
theorem repair_requires_changed_failed_field (field : CertificateField)
    (failed : B.Failed U a field) (repaired : RepresentationSAU B' U' a') :
    B'.FieldPasses U' a' field ∧
      ¬ (B.FieldPasses U a field ↔ B'.FieldPasses U' a' field) := by
  have passes := (representation_iff_all_fields B' U' a').mp repaired field
  exact ⟨passes, fun invariant => failed (invariant.mpr passes)⟩

theorem preserved_fields_cannot_repair (same : ∀ field,
    B.FieldPasses U a field ↔ B'.FieldPasses U' a' field)
    (failed : ∃ field, B.Failed U a field) : ¬ RepresentationSAU B' U' a' := by
  obtain ⟨field, failure⟩ := failed
  intro repaired
  exact (repair_requires_changed_failed_field B U a B' U' a' field failure repaired).2 (same field)

end SixBirdsSAU.Framework.CounterfeitPatterns
