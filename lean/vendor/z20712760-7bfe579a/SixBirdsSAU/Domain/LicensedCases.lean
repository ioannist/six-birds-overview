import SixBirdsSAU.Framework.InstrumentLicensing
import SixBirdsSAU.Domain.CrossCaseCertificates

/-! Actual case certificates instantiate the explicitly declared mathematical
licensing relation. Arbitrary external-instrument licensing remains a separate
semantic contract; the field-only policy control demonstrates this boundary. -/
noncomputable section
namespace SixBirdsSAU.Domain.LicensedCases
open Framework InstrumentLicensing Polynomial

abbrev imaginaryContext := updateRepresentation ImaginaryDefinitions.literalContext

abbrev imaginaryUpdate := ImaginaryDefinitions.quarterTurn
abbrev imaginaryAnswer := ImaginaryDefinitions.rootAnswer

/-- A concrete countermodel has all six actual witness claims accepted while
Useful is outside this instrument's scope. The mathematical certificate stays valid. -/
theorem imaginary_valid_but_unlicensed :
    ValSAU ImaginaryDefinitions.literalCertificate ∧
    fieldsAccepted imaginaryContext imaginaryUpdate imaginaryAnswer
      (certificateLedger imaginaryContext imaginaryUpdate imaginaryAnswer) fieldOnlyPolicy ∧
    ¬ Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (certificateLedger imaginaryContext imaginaryUpdate imaginaryAnswer)
      imaginaryContext fieldOnlyPolicy .useful PaperClaimStatus.accepted :=
  ⟨ImaginaryDefinitions.literalCertificate.validated,
    accepted_fields_do_not_force_useful imaginaryContext imaginaryUpdate imaginaryAnswer
      (updateRepresentationCertificate ImaginaryDefinitions.literalCertificate)⟩

theorem imaginary_licensed : MathematicalLicense imaginaryContext imaginaryUpdate imaginaryAnswer :=
  certificate_licensed imaginaryContext imaginaryUpdate imaginaryAnswer
    (updateRepresentationCertificate ImaginaryDefinitions.literalCertificate)

theorem calculus_licensed (x : ℝ) :
    MathematicalLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) :=
  certificate_licensed _ _ _ (PolynomialJets.jetCertificate x)

/-- A false lower claim is rejected even after explicitly registering it in the
ledger and permitting every metadata claim. -/
theorem imaginary_false_literalization_rejected :
    ¬ Claims (context imaginaryContext imaginaryUpdate imaginaryAnswer)
      (⟨declaredFields, fun _ => True⟩ : Ledger imaginaryContext.Claim)
      imaginaryContext mathematicalPolicy (.lower .quarterDescends) PaperClaimStatus.accepted :=
  false_lower_claim_rejected imaginaryContext imaginaryUpdate imaginaryAnswer _ _
    .quarterDescends ImaginaryDefinitions.quarter_does_not_descend

/-- Replacing the quarter-turn by the identity destroys actual non-descent.
All six fields remain registered and Useful remains inside the policy scope. -/
theorem imaginary_descending_update_unlicensed :
    ¬ MathematicalLicense imaginaryContext id imaginaryAnswer := by
  apply failed_field_blocks imaginaryContext id imaginaryAnswer _ _ .nonDescent
  intro nonDescent
  exact nonDescent ⟨id, fun _ => rfl⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
variable {k : Type w} [Field k] {V : Type z} {E : Type q}

omit [IsGalois K L] in
/-- Licensing is instantiated by the four actual same-data certificates. -/
theorem canonical_vector_licensed {p : K[X]} {x : ℝ} {G : GraphCohomology.Graph V E}
    {a : GraphCohomology.Cochain E k}
    (W : CrossCaseCertificates.CanonicalWitnessVector (L := L) p x G a) :
    MathematicalLicense imaginaryContext imaginaryUpdate imaginaryAnswer ∧
    MathematicalLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
    MathematicalLicense (GaloisRoots.invariantBridge p W.root) W.root (GaloisRoots.invariantReturn (K := K) W.root) ∧
    MathematicalLicense (GraphCohomology.obstructionBridge G a) a (.inr W.cycle) :=
  ⟨certificate_licensed _ _ _ (updateRepresentationCertificate W.imaginaryCertificate),
    certificate_licensed _ _ _ W.calculusCertificate,
    certificate_licensed _ _ _ W.galoisCertificate,
    certificate_licensed _ _ _ W.cohomologyCertificate⟩

/-- The mathematical licensing witnesses are constructed from source hypotheses,
not supplied as independent hypotheses that the desired claims are accepted. -/
theorem four_cases_licensed (p : K[X]) (x : ℝ) (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (irreducible : Irreducible p)
    (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits)
    (obstructed : GraphCohomology.classOf (k := k) G a ≠ 0) :
    ∃ (α : L) (γ : GraphCohomology.Cycle G k),
      MathematicalLicense imaginaryContext imaginaryUpdate imaginaryAnswer ∧
      MathematicalLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
      MathematicalLicense (GaloisRoots.invariantBridge p α) α (GaloisRoots.invariantReturn (K := K) α) ∧
      MathematicalLicense (GraphCohomology.obstructionBridge G a) a (.inr γ) := by
  let W := CrossCaseCertificates.canonicalWitnessVector (L := L) p x G a
    irreducible separable degree splits obstructed
  exact ⟨W.root, W.cycle, canonical_vector_licensed W⟩

/-- The same concrete real Q(sqrt(2))/rational triangle vector has licenses,
with its actual positive root and the previously derived numerical audits. -/
theorem concrete_vector_licensed (x : ℝ) :
    ∃ W : CrossCaseCertificates.CanonicalWitnessVector (L := GaloisRoots.SqrtTwo.RealExtension)
      GaloisRoots.SqrtTwo.polynomial x GraphCohomology.triangle (GraphCohomology.triangleWitness (k := ℚ)),
      W.root = GaloisRoots.SqrtTwo.realRoot ∧
      (GaloisRoots.invariantReturn (K := ℚ) W.root).trace = 0 ∧
      (GaloisRoots.invariantReturn (K := ℚ) W.root).norm = -2 ∧
      MathematicalLicense imaginaryContext imaginaryUpdate imaginaryAnswer ∧
      MathematicalLicense (PolynomialJets.jetBridge x) DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
      MathematicalLicense (GaloisRoots.invariantBridge GaloisRoots.SqrtTwo.polynomial W.root) W.root
        (GaloisRoots.invariantReturn (K := ℚ) W.root) ∧
      MathematicalLicense (GraphCohomology.obstructionBridge GraphCohomology.triangle
        (GraphCohomology.triangleWitness (k := ℚ))) (GraphCohomology.triangleWitness (k := ℚ)) (.inr W.cycle) := by
  obtain ⟨W, positiveRoot, _, trace, norm⟩ := CrossCaseCertificates.concrete_vector_exists x
  exact ⟨W, positiveRoot, trace, norm, canonical_vector_licensed W⟩

end SixBirdsSAU.Domain.LicensedCases
end
