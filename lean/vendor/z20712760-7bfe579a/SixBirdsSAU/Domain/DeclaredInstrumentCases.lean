import SixBirdsSAU.Framework.DeclaredInstrumentJudgment
import SixBirdsSAU.Domain.LicensedCases

/-! The four actual certificates instantiate all six declared instrument
policies and the raw proof-presence validation rule. The visibility ablation
uses the actual imaginary operation and its audited lower return. -/
noncomputable section
namespace SixBirdsSAU.Domain.DeclaredInstrumentCases
open Framework DeclaredInstrumentJudgment Polynomial

abbrev imaginaryContext := LicensedCases.imaginaryContext
abbrev imaginaryUpdate := LicensedCases.imaginaryUpdate
abbrev imaginaryAnswer := LicensedCases.imaginaryAnswer

/-- Extend the original imaginary instrument to field/usefulness claims while
retaining every original leaf policy, including its suppressed quarter-turn. -/
def imaginaryInstrument : InstrumentFor imaginaryContext :=
  { canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer with
    vis := fun claim => match claim with
      | .lower content => ImaginaryDefinitions.imaginaryInstrument.vis content
      | _ => (canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer).vis claim
    theta := fun claim => match claim with
      | .lower content => ImaginaryDefinitions.imaginaryInstrument.theta content
      | _ => (canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer).theta claim
    bridgePolicy := ImaginaryDefinitions.imaginaryInstrument.bridgePolicy
    auditPolicy := fun claim => match claim with
      | .lower content => ImaginaryDefinitions.imaginaryInstrument.auditPolicy content
      | _ => (canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer).auditPolicy claim
    sourcePolicy := fun claim => match claim with
      | .lower content => ImaginaryDefinitions.imaginaryInstrument.sourcePolicy content
      | _ => (canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer).sourcePolicy claim
    nonclaimRegister := fun claim => match claim with
      | .lower content => ImaginaryDefinitions.imaginaryInstrument.nonclaimRegister content
      | _ => (canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer).nonclaimRegister claim }

theorem imaginary_original_policies_preserved (content : ImaginaryDefinitions.PhaseClaim) :
    imaginaryInstrument.vis (.lower content) = ImaginaryDefinitions.imaginaryInstrument.vis content ∧
    imaginaryInstrument.theta (.lower content) = ImaginaryDefinitions.imaginaryInstrument.theta content ∧
    imaginaryInstrument.bridgePolicy = ImaginaryDefinitions.imaginaryInstrument.bridgePolicy ∧
    imaginaryInstrument.auditPolicy (.lower content) = ImaginaryDefinitions.imaginaryInstrument.auditPolicy content ∧
    imaginaryInstrument.sourcePolicy (.lower content) = ImaginaryDefinitions.imaginaryInstrument.sourcePolicy content ∧
    imaginaryInstrument.nonclaimRegister (.lower content) = ImaginaryDefinitions.imaginaryInstrument.nonclaimRegister content :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem imaginary_original_instrument_licensed :
    Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (certificateScope imaginaryContext imaginaryUpdate imaginaryAnswer) imaginaryContext
      imaginaryInstrument .useful PaperClaimStatus.accepted := by
  have licensed := certificate_licensed imaginaryContext imaginaryUpdate imaginaryAnswer
    (updateRepresentationCertificate ImaginaryDefinitions.literalCertificate)
  exact licensed

theorem imaginary_original_lower_claim_licensed :
    Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (certificateScope imaginaryContext imaginaryUpdate imaginaryAnswer) imaginaryContext
      imaginaryInstrument (.lower .squareDescends) PaperClaimStatus.accepted := by
  refine ⟨⟨rfl, rfl, ImaginaryDefinitions.square_descends, rfl, ?_⟩, rfl⟩
  exact ⟨Or.inl (by decide), ImaginaryDefinitions.square_descends, rfl, rfl, rfl, fun h => h rfl⟩

def imaginarySubmission : SubmittedCertificate imaginaryContext imaginaryUpdate imaginaryAnswer :=
  (updateRepresentationCertificate ImaginaryDefinitions.literalCertificate).submission

theorem imaginary_raw_validation_and_license :
    imaginarySubmission.validationGate = true ∧
    DeclaredLicense imaginaryContext imaginaryUpdate imaginaryAnswer := by
  have checked := proof_package_submission_validated
    imaginaryContext imaginaryUpdate imaginaryAnswer
    (updateRepresentationCertificate ImaginaryDefinitions.literalCertificate)
  have gate := (validationGate_iff_validated _ _ _ imaginarySubmission).mpr checked
  exact ⟨gate, submission_gate_licensed _ _ _ imaginarySubmission gate⟩

/-- The same actual certificate has all fields accepted, an unbridged suppressed
conclusion rejected, and an actual declared audited bridge restoring licensing. -/
theorem imaginary_visibility_ablation :
    fieldsAccepted imaginaryContext imaginaryUpdate imaginaryAnswer
      (certificateScope imaginaryContext imaginaryUpdate imaginaryAnswer)
      (suppressedUsefulInstrument imaginaryContext imaginaryUpdate imaginaryAnswer) ∧
    ¬ Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (certificateScope imaginaryContext imaginaryUpdate imaginaryAnswer) imaginaryContext
      (suppressedUsefulInstrument imaginaryContext imaginaryUpdate imaginaryAnswer)
      .useful PaperClaimStatus.accepted ∧
    Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (bridgedScope imaginaryContext imaginaryUpdate imaginaryAnswer) imaginaryContext
      (suppressedUsefulInstrument imaginaryContext imaginaryUpdate imaginaryAnswer)
      .useful PaperClaimStatus.accepted := by
  let W := updateRepresentationCertificate ImaginaryDefinitions.literalCertificate
  exact ⟨suppressed_fields_accepted _ _ _ W, suppressed_useful_unlicensed _ _ _,
    bridged_certificate_licensed _ _ _ W⟩

theorem imaginary_false_literalization_rejected :
    ¬ Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (⟨⟨InstrumentLicensing.declaredFields, fun _ => True⟩, [], fun _ _ => False⟩ : Scope imaginaryContext)
      imaginaryContext (canonicalInstrument imaginaryContext imaginaryUpdate imaginaryAnswer)
      (.lower .quarterDescends) PaperClaimStatus.accepted :=
  false_lower_claim_rejected imaginaryContext imaginaryUpdate imaginaryAnswer _ _
    .quarterDescends ImaginaryDefinitions.quarter_does_not_descend

/-- Even an instrument whose threshold accepts every claim cannot supply the
failed non-descent fact after replacing the quarter-turn by the identity. -/
theorem imaginary_identity_rejected_under_forged_threshold :
    ¬ Claims (context imaginaryContext id imaginaryAnswer)
      (certificateScope imaginaryContext id imaginaryAnswer) imaginaryContext
      ({ canonicalInstrument imaginaryContext id imaginaryAnswer with theta := fun _ => True })
      .useful PaperClaimStatus.accepted := by
  apply failed_field_blocks imaginaryContext id imaginaryAnswer _ _ .nonDescent
  intro nonDescent
  exact nonDescent ⟨id, fun _ => rfl⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
variable {k : Type w} [Field k] {V : Type z} {E : Type q}

omit [IsGalois K L] in
theorem canonical_vector_declared {p : K[X]} {x : ℝ} {G : GraphCohomology.Graph V E}
    {a : GraphCohomology.Cochain E k}
    (W : CrossCaseCertificates.CanonicalWitnessVector (L := L) p x G a) :
    DeclaredLicense imaginaryContext imaginaryUpdate imaginaryAnswer ∧
    DeclaredLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
    DeclaredLicense (GaloisRoots.invariantBridge p W.root) W.root (GaloisRoots.invariantReturn (K := K) W.root) ∧
    DeclaredLicense (GraphCohomology.obstructionBridge G a) a (.inr W.cycle) :=
  ⟨certificate_licensed _ _ _ (updateRepresentationCertificate W.imaginaryCertificate),
    certificate_licensed _ _ _ W.calculusCertificate,
    certificate_licensed _ _ _ W.galoisCertificate,
    certificate_licensed _ _ _ W.cohomologyCertificate⟩

theorem four_cases_declared (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits)
    (obstructed : GraphCohomology.classOf (k := k) G a ≠ 0) :
    ∃ (α : L) (γ : GraphCohomology.Cycle G k),
      DeclaredLicense imaginaryContext imaginaryUpdate imaginaryAnswer ∧
      DeclaredLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
      DeclaredLicense (GaloisRoots.invariantBridge p α) α (GaloisRoots.invariantReturn (K := K) α) ∧
      DeclaredLicense (GraphCohomology.obstructionBridge G a) a (.inr γ) := by
  let W := CrossCaseCertificates.canonicalWitnessVector (L := L) p x G a
    irreducible separable degree splits obstructed
  exact ⟨W.root, W.cycle, canonical_vector_declared W⟩

theorem concrete_vector_declared (x : ℝ) :
    ∃ W : CrossCaseCertificates.CanonicalWitnessVector (L := GaloisRoots.SqrtTwo.RealExtension)
      GaloisRoots.SqrtTwo.polynomial x GraphCohomology.triangle (GraphCohomology.triangleWitness (k := ℚ)),
      W.root = GaloisRoots.SqrtTwo.realRoot ∧
      (GaloisRoots.invariantReturn (K := ℚ) W.root).trace = 0 ∧
      (GaloisRoots.invariantReturn (K := ℚ) W.root).norm = -2 ∧
      DeclaredLicense imaginaryContext imaginaryUpdate imaginaryAnswer ∧
      DeclaredLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
      DeclaredLicense (GaloisRoots.invariantBridge GaloisRoots.SqrtTwo.polynomial W.root) W.root
        (GaloisRoots.invariantReturn (K := ℚ) W.root) ∧
      DeclaredLicense (GraphCohomology.obstructionBridge GraphCohomology.triangle
        (GraphCohomology.triangleWitness (k := ℚ))) (GraphCohomology.triangleWitness (k := ℚ)) (.inr W.cycle) := by
  obtain ⟨W, root, _, trace, norm⟩ := CrossCaseCertificates.concrete_vector_exists x
  exact ⟨W, root, trace, norm, canonical_vector_declared W⟩

end SixBirdsSAU.Domain.DeclaredInstrumentCases
end
