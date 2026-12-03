import SixBirdsSAU.Framework.SignatureRelabelling
import SixBirdsSAU.Domain.SignatureLawCases
import Mathlib.Data.Fin.Rev

/-!
Actual polynomial families survive a nontrivial change in sort numbering and
reversal of the primitive table. Direct target operations verify the generic
transport theorem. A type-correct changed coefficient readout fails on the
original certified epsilon direction and polynomial X. Relabelling also retains
both true and false algebraic laws in the extended zero-primitive example.
-/

noncomputable section
namespace SixBirdsSAU.Domain.SignatureRelabellingCases

open Framework Framework.SignatureSyntax Framework.SignaturePresentation Polynomial

def sortSwap : Fin 3 ≃ Fin 3 := Equiv.swap (0 : Fin 3) (1 : Fin 3)

def coefficientSignature : Signature :=
  ⟨3, [.arrow (.atom (0 : Fin 3)) (.atom (1 : Fin 3)),
    .arrow (.atom (0 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3))),
    .arrow (.atom (0 : Fin 3)) (.arrow (.atom (0 : Fin 3)) (.atom (0 : Fin 3))),
    .arrow (.atom (1 : Fin 3)) (.atom (0 : Fin 3)), .atom (1 : Fin 3)]⟩

def coefficientRelabelling : Relabelling SignatureSyntaxCases.coefficientSignature coefficientSignature where
  sorts := sortSwap
  primitives := Fin.revPerm
  typed := by
    intro p
    fin_cases p <;> rfl

def coefficientProgram : Term coefficientSignature []
    (.arrow (.atom (0 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (1 : Fin 3)))) :=
  .lambda (.lambda (.apply (Term.primitive (Sig := coefficientSignature) (0 : Fin 5))
    (.apply (.apply (Term.primitive (Sig := coefficientSignature) (1 : Fin 5))
      (.apply (.apply (Term.primitive (Sig := coefficientSignature) (2 : Fin 5))
        (.apply (Term.primitive (Sig := coefficientSignature) (3 : Fin 5))
          (Term.primitive (Sig := coefficientSignature) (4 : Fin 5))))
        (.variable (.there .here)))) (.variable .here))))

theorem mapped_program : SignatureSyntaxCases.coefficientProgram.map coefficientRelabelling =
    coefficientProgram := rfl

def coefficientProfile : SignatureSyntax.Profile coefficientSignature :=
  coefficientRelabelling.profile SignatureSyntaxCases.coefficientProfile

variable {R : Type u} [CommRing R]

def coefficientInterpretation (x : R) : Interpretation coefficientSignature where
  carriers := ![DualNumber R, R, R[X]]
  primitives := Fin.cases (fun (a : DualNumber R) => a.snd)
    (Fin.cases (fun (a : DualNumber R) (p : R[X]) => aeval a p)
      (Fin.cases (fun (a b : DualNumber R) => a + b)
        (Fin.cases TrivSqZeroExt.inl (Fin.cases x (fun i => Fin.elim0 i)))))

def coefficientSemantics (x : R) : Semantics coefficientRelabelling
    (SignatureSyntaxCases.coefficientInterpretation x) (coefficientInterpretation x) where
  carriers := Fin.cases (Equiv.refl R)
    (Fin.cases (Equiv.refl (DualNumber R)) (Fin.cases (Equiv.refl R[X]) (fun i => Fin.elim0 i)))
  operations := by
    intro p
    fin_cases p <;> rfl

theorem coefficient_constructor (x : R) (eta : DualNumber R) :
    coefficientProgram.eval (coefficientInterpretation x) (Environment.empty _) eta =
      (PolynomialJets.jetBridge x).expression eta := rfl

def coefficientRealization (x : ℝ) :
    Realization (ProfileTransferCases.coefficientBridge x) coefficientProfile :=
  Semantics.transportRealization (SignatureSyntaxCases.coefficientRealization x)
    (coefficientInterpretation x) (coefficientSemantics x)

def coefficientFamily : Family ProfileTransferCases.coefficientSchema coefficientProfile :=
  ⟨coefficientRealization, rfl⟩

def coefficientCertified (x : ℝ) :
    CertifiedRealization (ProfileTransferCases.coefficientBridge x) coefficientProfile
      DualNumber.eps (PolynomialJets.derivativeAnswer x) :=
  coefficientFamily.certified (ProfileTransferCases.coefficientInstance x)

theorem distinct_signatures : SignatureSyntaxCases.coefficientSignature ≠ coefficientSignature := by
  intro equal
  have first := congrArg (fun S : Signature => S.primitiveTypes.map
    (fun t => match t with | .atom _ => true | .arrow _ _ => false | .product _ _ => false)) equal
  cases first

theorem primitive_identity_is_not_typed :
    ¬ ∀ p : Fin 5, (SignatureSyntaxCases.coefficientSignature.primitiveType p).map sortSwap =
      coefficientSignature.primitiveType p := by
  intro same
  have h := same (0 : Fin 5)
  cases h

def sourceCandidate (x : ℝ) : Candidate SignatureSyntaxCases.coefficientSignature :=
  ⟨SignatureSyntaxCases.coefficientProfile, ProfileTransferCases.coefficientSchema,
    SignatureSyntaxCases.coefficientFamily, (ProfileTransferCases.coefficientInstance x).submitted⟩

def targetCandidate (x : ℝ) : Candidate coefficientSignature :=
  coefficientRelabelling.transportCandidate (sourceCandidate x)

theorem original_certified_candidate_preserved (x : ℝ) :
    CandidatesEquivalent (sourceCandidate x) (targetCandidate x) ∧
    (targetCandidate x).raw.Validated ∧
    (targetCandidate x).raw.submission = (sourceCandidate x).raw.submission :=
  ⟨candidates_equivalent_relabel _ _,
    ProfileTransfer.submitted_certificate_validated _, rfl⟩

def missingCandidate (x : ℝ) : Candidate SignatureSyntaxCases.coefficientSignature :=
  ⟨SignatureSyntaxCases.coefficientProfile, ProfileTransferCases.coefficientSchema,
    SignatureSyntaxCases.coefficientFamily, ProfilePresentationCases.emptyCoefficientSubmission x⟩

theorem relabelling_does_not_supply_evidence (x : ℝ) :
    CandidatesEquivalent (missingCandidate x) (coefficientRelabelling.transportCandidate (missingCandidate x)) ∧
    ¬ (coefficientRelabelling.transportCandidate (missingCandidate x)).raw.Validated := by
  refine ⟨candidates_equivalent_relabel _ _, ?_⟩
  intro checked
  exact ProfileSyntax.empty_submission_unvalidated _ _ _
    ((ProfileSyntax.encoded_submission_validated_iff _ _ _ _).mpr checked)

def coefficientPresentation : Presentation.{0}
    ⟨SignatureSyntaxCases.coefficientSignature, SignatureSyntaxCases.coefficientProfile⟩
    ⟨coefficientSignature, coefficientProfile⟩ :=
  .relabel coefficientRelabelling SignatureSyntaxCases.coefficientProfile

def reverseCertified (x : ℝ) :
    CertifiedRealization (ProfileTransferCases.coefficientBridge x) SignatureSyntaxCases.coefficientProfile
      DualNumber.eps (PolynomialJets.derivativeAnswer x) :=
  coefficientPresentation.symm.transportCertificate (coefficientCertified x)

theorem reverse_preserves_constructor (x : ℝ) (eta : DualNumber ℝ) :
    (reverseCertified x).realization.decodedExpression eta =
      (ProfileTransferCases.coefficientBridge x).expression eta :=
  Realization.decoded_expression _ _

def etaProgram : Term coefficientSignature []
    (.arrow (.atom (0 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (1 : Fin 3)))) :=
  .lambda (.apply (coefficientProgram.rename
    (fun (t : Ty 3) (v : Variable [] t) => nomatch v)) (.variable .here))

def etaProfile : SignatureSyntax.Profile coefficientSignature :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom (0 : Fin 3), .arrow (.atom (2 : Fin 3)) (.atom (1 : Fin 3)), etaProgram⟩⟩

def etaIso : Iso coefficientProfile etaProfile :=
  ⟨rfl, .refl _, .refl _, fun _ _ => rfl⟩

def composedPresentation : Presentation.{0}
    ⟨SignatureSyntaxCases.coefficientSignature, SignatureSyntaxCases.coefficientProfile⟩
    ⟨coefficientSignature, etaProfile⟩ :=
  coefficientPresentation.trans (.same _ _ etaIso)

def composedCertified (x : ℝ) :
    CertifiedRealization (ProfileTransferCases.coefficientBridge x) etaProfile
      DualNumber.eps (PolynomialJets.derivativeAnswer x) :=
  composedPresentation.transportCertificate
    (SignatureSyntaxCases.coefficientFamily.certified (ProfileTransferCases.coefficientInstance x))

theorem composed_certificate_original (x : ℝ) :
    (composedCertified x).certificate = (ProfileTransferCases.coefficientInstance x).certificate := rfl

def changedReadout (x : ℝ) : Interpretation coefficientSignature where
  carriers := ![DualNumber ℝ, ℝ, ℝ[X]]
  primitives := Fin.cases (fun (a : DualNumber ℝ) => -a.snd)
    (Fin.cases (fun (a : DualNumber ℝ) (p : ℝ[X]) => aeval a p)
      (Fin.cases (fun (a b : DualNumber ℝ) => a + b)
        (Fin.cases TrivSqZeroExt.inl (Fin.cases x (fun i => Fin.elim0 i)))))

/-- A genuine change of the audit operation, on the certified promoted input. -/
theorem changed_readout_control (x : ℝ) :
    coefficientProgram.eval (changedReadout x) (Environment.empty _) DualNumber.eps (X : ℝ[X]) ≠
      (ProfileTransferCases.coefficientBridge x).expression DualNumber.eps (X : ℝ[X]) := by
  change -(aeval (TrivSqZeroExt.inl x + DualNumber.eps) (X : ℝ[X])).snd ≠
    (aeval (TrivSqZeroExt.inl x + DualNumber.eps) (X : ℝ[X])).snd
  rw [Polynomial.aeval_X]
  change -(0 + 1 : ℝ) ≠ 0 + 1
  norm_num

def extendedSignature : Signature :=
  ⟨3, [.atom (0 : Fin 3), .arrow (.atom (0 : Fin 3)) (.atom (1 : Fin 3)),
    .arrow (.atom (0 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3))),
    .arrow (.atom (0 : Fin 3)) (.arrow (.atom (0 : Fin 3)) (.atom (0 : Fin 3))),
    .arrow (.atom (1 : Fin 3)) (.atom (0 : Fin 3)), .atom (1 : Fin 3)]⟩

def extendedRelabelling : Relabelling SignatureLawCases.signature extendedSignature where
  sorts := sortSwap
  primitives := Fin.revPerm
  typed := by
    intro p
    fin_cases p <;> rfl

theorem relabelled_zero_model (x : R) :
    (Theory.map extendedRelabelling SignatureLawCases.theory.laws).Models
      (extendedRelabelling.interpretation (SignatureLawCases.interpretation x 0)) :=
  (Theory.models_map_iff (extendedRelabelling.semantics _) _).mpr
    (SignatureLawCases.actual_model x)

theorem relabelled_false_zero (x : ℝ) :
    ¬ (SignatureLawCases.rightZero.map extendedRelabelling).Holds
      (extendedRelabelling.interpretation (SignatureLawCases.interpretation x DualNumber.eps)) := by
  intro holds
  exact SignatureLawCases.false_zero_law_control x
    ((SignatureLawCases.rightZero.holds_map_iff (extendedRelabelling.semantics _)).mp holds)

def relabelledExtendedCertificate (x : ℝ) :
    CertifiedRealization (ProfileTransferCases.coefficientBridge x)
      (extendedRelabelling.profile SignatureLawCases.profile)
      DualNumber.eps (PolynomialJets.derivativeAnswer x) :=
  extendedRelabelling.transportCertificate (SignatureLawCases.certified x)

/-- The broader relation still supplies no material carrier isomorphism. -/
theorem erased_packages_do_not_identify_carriers :
    CandidatesEquivalent SignatureSyntaxCases.fourCandidate SignatureSyntaxCases.eightCandidate ∧
    ¬ Nonempty (Cases.Imaginary.C4 ≃ Fin 8) ∧
    ProfileTransferCases.fourInstance.submitted.Validated ∧
    ProfileTransferCases.eightInstance.submitted.Validated :=
  ⟨⟨.same _ _ (Iso.refl _)⟩, ProfileErasure.four_eight_not_isomorphic,
    ProfileTransfer.submitted_certificate_validated _, ProfileTransfer.submitted_certificate_validated _⟩

end SixBirdsSAU.Domain.SignatureRelabellingCases
