import SixBirdsSAU.Framework.SignaturePresentation
import SixBirdsSAU.Domain.ProfilePresentationCases
import Mathlib.Data.Fin.Tuple.Basic

/-!
The original four families inhabit an arbitrary-signature grammar. Each finite
signature is a symbolic sort count and list of primitive type descriptors.
Interpretations assign the actual original operations, and equations hold on
every promoted input. The lower problem, answer and certificate are retained.
-/

noncomputable section
namespace SixBirdsSAU.Domain.SignatureSyntaxCases

open Framework Framework.SignatureSyntax Framework.SignaturePresentation Polynomial

def rootSignature : Signature := ⟨1, []⟩

def rootStepType : Ty 1 := .arrow (.atom (0 : Fin 1)) (.atom (0 : Fin 1))

def rootBody : Nat → Term rootSignature [.atom (0 : Fin 1), rootStepType] (.atom (0 : Fin 1))
  | 0 => .variable .here
  | n + 1 => .apply (.variable (.there .here)) (rootBody n)

def rootPower (n : Nat) : Term rootSignature [] (.arrow rootStepType rootStepType) :=
  .lambda (.lambda (rootBody n))

def rootProfile (n : Nat) : SignatureSyntax.Profile rootSignature :=
  ⟨ProfileSyntax.representationSkeleton, ⟨rootStepType, rootStepType, rootPower n⟩⟩

def coefficientSignature : Signature :=
  ⟨3, [.atom (0 : Fin 3), .arrow (.atom (0 : Fin 3)) (.atom (1 : Fin 3)),
    .arrow (.atom (1 : Fin 3)) (.arrow (.atom (1 : Fin 3)) (.atom (1 : Fin 3))),
    .arrow (.atom (1 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (1 : Fin 3))), .arrow (.atom (1 : Fin 3)) (.atom (0 : Fin 3))]⟩

def coefficientProgram : Term coefficientSignature []
    (.arrow (.atom (1 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3)))) :=
  .lambda (.lambda (.apply ((Term.primitive (Sig := coefficientSignature) (4 : Fin 5)))
    (.apply (.apply ((Term.primitive (Sig := coefficientSignature) (3 : Fin 5)))
      (.apply (.apply ((Term.primitive (Sig := coefficientSignature) (2 : Fin 5))) (.apply ((Term.primitive (Sig := coefficientSignature) (1 : Fin 5))) ((Term.primitive (Sig := coefficientSignature) (0 : Fin 5)))))
        (.variable (.there .here)))) (.variable .here))))

def coefficientProfile : SignatureSyntax.Profile coefficientSignature :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom (1 : Fin 3), .arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3)), coefficientProgram⟩⟩

def invariantSignature : Signature :=
  ⟨2, [.arrow (.atom (1 : Fin 2)) (.arrow (.atom (0 : Fin 2)) (.atom (0 : Fin 2))),
    .arrow (.arrow (.atom (1 : Fin 2)) (.atom (0 : Fin 2))) (.atom (0 : Fin 2)),
    .arrow (.arrow (.atom (1 : Fin 2)) (.atom (0 : Fin 2))) (.atom (0 : Fin 2))]⟩

def orbitBody : Term invariantSignature [.atom (1 : Fin 2), .atom (0 : Fin 2)] (.atom (0 : Fin 2)) :=
  .apply (.apply ((Term.primitive (Sig := invariantSignature) (0 : Fin 3))) (.variable .here)) (.variable (.there .here))

def invariantProgram : Term invariantSignature []
    (.arrow (.atom (0 : Fin 2)) (.product (.atom (0 : Fin 2)) (.atom (0 : Fin 2)))) :=
  .lambda (.pair (.apply ((Term.primitive (Sig := invariantSignature) (1 : Fin 3))) (.lambda orbitBody))
    (.apply ((Term.primitive (Sig := invariantSignature) (2 : Fin 3))) (.lambda orbitBody)))

def invariantProfile : SignatureSyntax.Profile invariantSignature :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom (0 : Fin 2), .product (.atom (0 : Fin 2)) (.atom (0 : Fin 2)), invariantProgram⟩⟩

def obstructionSignature : Signature :=
  ⟨4, [.arrow (.atom (0 : Fin 4)) (.atom (1 : Fin 4)), .arrow (.atom (2 : Fin 4)) (.arrow (.atom (0 : Fin 4)) (.atom (3 : Fin 4)))]⟩

def obstructionProgram : Term obstructionSignature []
    (.arrow (.atom (0 : Fin 4)) (.product (.atom (1 : Fin 4)) (.arrow (.atom (2 : Fin 4)) (.atom (3 : Fin 4))))) :=
  .lambda (.pair (.apply ((Term.primitive (Sig := obstructionSignature) (0 : Fin 2))) (.variable .here))
    (.lambda (.apply (.apply ((Term.primitive (Sig := obstructionSignature) (1 : Fin 2))) (.variable .here))
      (.variable (.there .here)))))

def obstructionProfile : SignatureSyntax.Profile obstructionSignature :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom (0 : Fin 4), .product (.atom (1 : Fin 4)) (.arrow (.atom (2 : Fin 4)) (.atom (3 : Fin 4))), obstructionProgram⟩⟩

def rootInterpretation (X : Type u) : Interpretation rootSignature where
  carriers := fun _ => X
  primitives := fun (i : Fin 0) => Fin.elim0 i

theorem root_body_eval {X : Type u} (U : X → X) (x : X) (n : Nat) :
    (rootBody n).eval (rootInterpretation X)
      (((Environment.empty (rootInterpretation X)).extend (Sig := rootSignature) (t := rootStepType) U).extend (Sig := rootSignature)
        (t := (.atom (0 : Fin 1) : Ty 1)) x) = U^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change U ((rootBody n).eval (rootInterpretation X) _) = U^[n + 1] x
    rw [ih, Function.iterate_succ_apply']

theorem root_power_eval {X : Type u} (n : Nat) (U : X → X) :
    (rootPower n).eval (rootInterpretation X) (Environment.empty _) U = U^[n] := by
  funext x
  exact root_body_eval U x n

def rootRealization (material : ProfileErasure.RootMaterial) :
    Realization (ProfileTransferCases.rootSchema.bridge material) (rootProfile 2) :=
  ⟨rootInterpretation material.State, Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

def rootFamily : Family ProfileTransferCases.rootSchema (rootProfile 2) :=
  ⟨rootRealization, rfl⟩

def literalRootRealization : Realization (updateRepresentation ImaginaryDefinitions.literalContext)
    (rootProfile 2) :=
  ⟨rootInterpretation ImaginaryDefinitions.Phase, Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

def literalRootFamily : Family ProfileTransferCases.imaginarySchema (rootProfile 2) :=
  ⟨fun _ => literalRootRealization, rfl⟩

variable {R : Type u} [CommRing R]

def coefficientInterpretation (x : R) : Interpretation coefficientSignature where
  carriers := ![R, DualNumber R, R[X]]
  primitives := Fin.cases x (Fin.cases TrivSqZeroExt.inl
    (Fin.cases (fun (a b : DualNumber R) => a + b)
      (Fin.cases (fun (a : DualNumber R) (p : R[X]) => aeval a p)
        (Fin.cases (fun (a : DualNumber R) => a.snd) (fun i => Fin.elim0 i)))))

theorem coefficient_program_eval (x : R) (U : DualNumber R) :
    coefficientProgram.eval (coefficientInterpretation x) (Environment.empty _) U =
      (PolynomialJets.jetBridge x).expression U := rfl

def coefficientRealization (x : ℝ) :
    Realization (ProfileTransferCases.coefficientBridge x) coefficientProfile :=
  ⟨coefficientInterpretation x, Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

def coefficientFamily : Family ProfileTransferCases.coefficientSchema coefficientProfile :=
  ⟨coefficientRealization, rfl⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

def invariantInterpretation : Interpretation.{max u v} invariantSignature where
  carriers := ![ULift.{u} L, ULift.{max u v} (L ≃ₐ[K] L)]
  primitives := Fin.cases
    (fun (σ : ULift.{max u v} (L ≃ₐ[K] L)) (a : ULift.{u} L) => ULift.up (σ.down a.down))
    (Fin.cases (fun f => ULift.up (∑ σ : L ≃ₐ[K] L, (f (ULift.up σ)).down))
      (Fin.cases (fun f => ULift.up (∏ σ : L ≃ₐ[K] L, (f (ULift.up σ)).down)) (fun i => Fin.elim0 i)))

omit [IsGalois K L] in
theorem invariant_program_eval (U : L) :
    invariantProgram.eval (invariantInterpretation (K := K) (L := L)) (Environment.empty _) (ULift.up U) =
      (ULift.up (∑ σ : L ≃ₐ[K] L, σ U), ULift.up (∏ σ : L ≃ₐ[K] L, σ U)) := rfl

def invariantRealization (p : K[X]) (α : L) :
    Realization (ProfileTransferCases.invariantBridge p α) invariantProfile :=
  ⟨invariantInterpretation (K := K) (L := L), Equiv.ulift.symm,
    Equiv.prodCongr Equiv.ulift.symm Equiv.ulift.symm, fun _ => rfl⟩

def invariantFamily : Family (ProfileTransferCases.invariantSchema (K := K) (L := L)) invariantProfile :=
  ⟨fun material => invariantRealization material.1 material.2, rfl⟩

variable {k : Type w} [Field k] {V : Type z} {E : Type q}

def obstructionInterpretation (G : GraphCohomology.Graph V E) :
    Interpretation.{max z q w} obstructionSignature where
  carriers := ![ULift.{max z q w} (GraphCohomology.Cochain E k),
    ULift.{max z q w} (GraphCohomology.Obstruction G k),
    ULift.{max z q w} (GraphCohomology.Cycle G k), ULift.{max z q w} k]
  primitives := Fin.cases
    (fun (a : ULift.{max z q w} (GraphCohomology.Cochain E k)) =>
      ULift.up (GraphCohomology.classOf (k := k) G a.down))
    (Fin.cases (fun (γ : ULift.{max z q w} (GraphCohomology.Cycle G k))
      (a : ULift.{max z q w} (GraphCohomology.Cochain E k)) =>
        ULift.up (GraphCohomology.period γ.down a.down)) (fun i => Fin.elim0 i))

theorem obstruction_program_eval (G : GraphCohomology.Graph V E) (U : GraphCohomology.Cochain E k) :
    obstructionProgram.eval (obstructionInterpretation (k := k) G) (Environment.empty _) (ULift.up U) =
      (ULift.up (GraphCohomology.classOf (k := k) G U),
        fun γ => ULift.up (GraphCohomology.period γ.down U)) := rfl

def obstructionRealization (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) :
    Realization (ProfileTransferCases.obstructionBridge (k := k) G a) obstructionProfile :=
  ⟨obstructionInterpretation (k := k) G, Equiv.ulift.symm,
    Equiv.prodCongr Equiv.ulift.symm MechanismSyntaxCases.liftFunctionEquiv, fun _ => rfl⟩

def obstructionFamily (G : GraphCohomology.Graph V E) :
    Family (ProfileTransferCases.obstructionSchema (k := k) G) obstructionProfile :=
  ⟨fun material => obstructionRealization G material.1, rfl⟩

def canonicalProfiles : List ErasedProfile :=
  [⟨rootSignature, rootProfile 2⟩, ⟨coefficientSignature, coefficientProfile⟩,
    ⟨invariantSignature, invariantProfile⟩, ⟨obstructionSignature, obstructionProfile⟩]

/-- The same literal numerical phase, polynomial, real quadratic root and
rational triangle have actual certificates in the general finite grammar. -/
theorem canonical_instances (x : ℝ) :
    Nonempty (CertifiedRealization.{0} (updateRepresentation ImaginaryDefinitions.literalContext)
      (rootProfile 2) ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer) ∧
    Nonempty (CertifiedRealization.{0} (ProfileTransferCases.coefficientBridge x) coefficientProfile
      DualNumber.eps (PolynomialJets.derivativeAnswer x)) ∧
    (∃ α : GaloisRoots.SqrtTwo.RealExtension,
      Nonempty (CertifiedRealization.{0} (ProfileTransferCases.invariantBridge
        GaloisRoots.SqrtTwo.polynomial α) invariantProfile α
        (GaloisRoots.ProblemDefinitions.traceAnswer (K := ℚ) α))) ∧
    (∃ γ : GraphCohomology.Cycle GraphCohomology.triangle ℚ,
      Nonempty (CertifiedRealization.{0} (ProfileTransferCases.obstructionBridge GraphCohomology.triangle
        (GraphCohomology.triangleWitness (k := ℚ))) obstructionProfile
        (GraphCohomology.triangleWitness (k := ℚ)) (.inr γ))) := by
  obtain ⟨W, _⟩ := CrossCaseCertificates.concrete_vector_exists x
  have degree : 1 < GaloisRoots.SqrtTwo.polynomial.natDegree := by
    norm_num [GaloisRoots.SqrtTwo.polynomial]
  exact ⟨⟨literalRootFamily.certified ProfileTransferCases.imaginaryInstance⟩,
    ⟨coefficientFamily.certified (ProfileTransferCases.coefficientInstance x)⟩,
    ⟨W.root, ⟨(invariantFamily (K := ℚ) (L := GaloisRoots.SqrtTwo.RealExtension)).certified
      (ProfileTransferCases.invariantInstance _ GaloisRoots.SqrtTwo.polynomial_irreducible degree
        W.root W.secondRoot W.rootEquation W.secondRootEquation W.distinctRoots)⟩⟩,
    ⟨W.cycle, ⟨(obstructionFamily (k := ℚ) GraphCohomology.triangle).certified
      (ProfileTransferCases.obstructionInstance _ _ W.cycle W.nonzeroPeriod)⟩⟩⟩

def fourCandidate : Candidate rootSignature :=
  ⟨rootProfile 2, ProfileTransferCases.rootSchema, rootFamily, ProfileTransferCases.fourInstance.submitted⟩

def eightCandidate : Candidate rootSignature :=
  ⟨rootProfile 2, ProfileTransferCases.rootSchema, rootFamily, ProfileTransferCases.eightInstance.submitted⟩

theorem erased_packages_do_not_identify_carriers :
    ProfileEquivalent fourCandidate eightCandidate ∧
    ¬ Nonempty (Cases.Imaginary.C4 ≃ Fin 8) ∧
    ProfileTransferCases.fourInstance.submitted.Validated ∧
    ProfileTransferCases.eightInstance.submitted.Validated :=
  ⟨equivalent_refl _, ProfileErasure.four_eight_not_isomorphic,
    ProfileTransfer.submitted_certificate_validated _, ProfileTransfer.submitted_certificate_validated _⟩

end SixBirdsSAU.Domain.SignatureSyntaxCases
