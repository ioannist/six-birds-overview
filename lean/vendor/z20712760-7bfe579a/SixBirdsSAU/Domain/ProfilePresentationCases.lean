import SixBirdsSAU.Framework.ProfilePresentation
import SixBirdsSAU.Domain.MechanismSyntaxCases

/-!
Each family typing map retains its actual original problem and all material
parameters. A nonidentity presentation swaps invariant output coordinates and
transports the decoding equivalence, so the original answer is still returned.
Missing submitted evidence is preserved even when a certificate exists.
-/

noncomputable section
namespace SixBirdsSAU.Domain.ProfilePresentationCases

open Framework Framework.MechanismSyntax Framework.ProfilePresentation Polynomial

def rootFamily : Family ProfileTransferCases.rootSchema (rootProfile 2) :=
  ⟨MechanismSyntaxCases.rootRealization, rfl⟩

def literalRootFamily : Family ProfileTransferCases.imaginarySchema (rootProfile 2) :=
  ⟨fun _ => MechanismSyntaxCases.literalRootRealization, rfl⟩

def coefficientFamily : Family ProfileTransferCases.coefficientSchema coefficientProfile :=
  ⟨MechanismSyntaxCases.coefficientRealization, rfl⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

def invariantFamily : Family (ProfileTransferCases.invariantSchema (K := K) (L := L)) invariantProfile :=
  ⟨fun material => MechanismSyntaxCases.invariantRealization material.1 material.2, rfl⟩

variable {k : Type w} [Field k] {V : Type z} {E : Type q}

def obstructionFamily (G : GraphCohomology.Graph V E) :
    Family (ProfileTransferCases.obstructionSchema (k := k) G) obstructionProfile :=
  ⟨fun material => MechanismSyntaxCases.obstructionRealization G material.1, rfl⟩

def swappedInvariantProgram : Term .invariant []
    (.arrow (.atom .promoted) (.product (.atom .promoted) (.atom .promoted))) :=
  .lambda (.pair (.apply (.symbol .orbitProduct) (.lambda orbitBody))
    (.apply (.symbol .orbitSum) (.lambda orbitBody)))

def swappedInvariantProfile : MechanismSyntax.Profile .invariant :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom .promoted, .product (.atom .promoted) (.atom .promoted), swappedInvariantProgram⟩⟩

def invariantSwapIso : Iso invariantProfile swappedInvariantProfile :=
  ⟨rfl, .refl _, .swap _ _, fun _ _ => rfl⟩

/-- Equality of programs is stricter than presentation isomorphism. This
interpretation tests only syntax; no field or Galois law is claimed for it. -/
def separatingInterpretation : Interpretation .invariant where
  carriers
    | .promoted => Nat
    | .automorphism => Unit
  symbols
    | .action => fun _ x => x
    | .orbitSum => fun _ => (0 : Nat)
    | .orbitProduct => fun _ => (1 : Nat)

theorem swap_is_not_program_equality : invariantProgram ≠ swappedInvariantProgram := by
  intro equal
  have values := congrArg (fun term => term.eval separatingInterpretation
    (Environment.empty separatingInterpretation) (0 : Nat)) equal
  exact Nat.zero_ne_one (congrArg Prod.fst values)

theorem nonidentity_presentation_equivalent : Equivalent.{0} invariantProfile swappedInvariantProfile :=
  ⟨invariantSwapIso⟩

def swappedInvariantFamily : Family (ProfileTransferCases.invariantSchema (K := K) (L := L))
    swappedInvariantProfile :=
  (invariantFamily (K := K) (L := L)).transport invariantSwapIso

omit [IsGalois K L] in
theorem swapped_actual_invariant_values (U : L) :
    swappedInvariantProgram.eval (MechanismSyntaxCases.invariantInterpretation (K := K) (L := L))
      (Environment.empty _) (ULift.up U) =
      (ULift.up (∏ σ : L ≃ₐ[K] L, σ U), ULift.up (∑ σ : L ≃ₐ[K] L, σ U)) := rfl

/-- Coordinate order changes while the exact original root-use answer,
problem, selected structure and six-field certificate remain the same. -/
def swappedInvariantCertified (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    CertifiedRealization (ProfileTransferCases.invariantBridge p α) swappedInvariantProfile α
      (GaloisRoots.ProblemDefinitions.traceAnswer (K := K) α) :=
  (swappedInvariantFamily (K := K) (L := L)).certified
    (ProfileTransferCases.invariantInstance p irreducible degree α β rootα rootβ different)

def fourCandidate : Candidate .root :=
  ⟨rootProfile 2, ProfileTransferCases.rootSchema, rootFamily, ProfileTransferCases.fourInstance.submitted⟩

def eightCandidate : Candidate .root :=
  ⟨rootProfile 2, ProfileTransferCases.rootSchema, rootFamily, ProfileTransferCases.eightInstance.submitted⟩

theorem erased_families_do_not_identify_carriers :
    ProfileEquivalent fourCandidate eightCandidate ∧
    ¬ Nonempty (Cases.Imaginary.C4 ≃ Fin 8) ∧
    ProfileTransferCases.fourInstance.submitted.Validated ∧
    ProfileTransferCases.eightInstance.submitted.Validated :=
  ⟨equivalent_refl _, ProfileErasure.four_eight_not_isomorphic,
    ProfileTransfer.submitted_certificate_validated _, ProfileTransfer.submitted_certificate_validated _⟩

def emptyCoefficientSubmission (x : ℝ) : ProfileTransfer.RawInstance ProfileTransferCases.coefficientSchema :=
  ⟨x, emptySubmission _ _ _⟩

theorem family_typing_preserves_missing_evidence (x : ℝ) :
    RepresentationSAU (ProfileTransferCases.coefficientBridge x) DualNumber.eps
      (PolynomialJets.derivativeAnswer x) ∧
    ¬ (coefficientFamily.submission (emptyCoefficientSubmission x)).Validated := by
  refine ⟨⟨(ProfileTransferCases.coefficientInstance x).certificate⟩, ?_⟩
  exact ProfileSyntax.empty_submission_unvalidated _ _ _

end SixBirdsSAU.Domain.ProfilePresentationCases
