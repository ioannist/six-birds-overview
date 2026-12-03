import SixBirdsSAU.Framework.MechanismSyntax
import SixBirdsSAU.Domain.ProfileSyntaxCases
import Mathlib.Logic.Function.Iterate

/-!
The retained expression bodies evaluate to the existing representation
constructors for all promoted inputs, including inputs that fail the certificate
conditions. The interpretation assigns actual algebraic operations; it does not
receive the selected constructor as an uninterpreted primitive or a truth flag.
Universe lifts retain the original fields, graphs, cochains and automorphisms.
-/

noncomputable section
namespace SixBirdsSAU.Domain.MechanismSyntaxCases

open Framework Framework.MechanismSyntax Polynomial

def rootInterpretation (X : Type u) : Interpretation .root where
  carriers := fun _ => X
  symbols := fun s => nomatch s

theorem root_body_eval {X : Type u} (U : X → X) (x : X) (n : Nat) :
    (rootBody n).eval (rootInterpretation X)
      (((Environment.empty (rootInterpretation X)).extend (t := rootStepType) U).extend
        (t := (.atom RootSort.state : Ty .root)) x) = U^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change U ((rootBody n).eval (rootInterpretation X) _) = U^[n + 1] x
    rw [ih, Function.iterate_succ_apply']

theorem root_power_eval {X : Type u} (n : Nat) (U : X → X) :
    (rootPower n).eval (rootInterpretation X) (Environment.empty (rootInterpretation X)) U =
      U^[n] := by
  funext x
  exact root_body_eval U x n

def rootRealization (M : ProfileErasure.RootMaterial) :
    Realization (ProfileTransferCases.rootSchema.bridge M) (MechanismSyntax.rootProfile 2) where
  interpretation := rootInterpretation M.State
  structureEquiv := Equiv.refl _
  expressionEquiv := Equiv.refl _
  evaluates := fun _ => rfl

def literalRootRealization : Realization
    (updateRepresentation ImaginaryDefinitions.literalContext) (MechanismSyntax.rootProfile 2) where
  interpretation := rootInterpretation ImaginaryDefinitions.Phase
  structureEquiv := Equiv.refl _
  expressionEquiv := Equiv.refl _
  evaluates := fun _ => rfl

variable {R : Type u} [CommRing R]

def coefficientInterpretation (x : R) : Interpretation .coefficient where
  carriers
    | .base => R
    | .promoted => DualNumber R
    | .polynomial => R[X]
  symbols
    | .point => x
    | .embed => TrivSqZeroExt.inl
    | .add => fun (a b : DualNumber R) => a + b
    | .polynomialEval => fun (a : DualNumber R) (p : R[X]) => aeval a p
    | .coefficient => fun (a : DualNumber R) => a.snd

theorem coefficient_program_eval (x : R) (U : DualNumber R) :
    coefficientProgram.eval (coefficientInterpretation x)
      (Environment.empty (coefficientInterpretation x)) U =
      (PolynomialJets.jetBridge x).expression U := rfl

def coefficientRawRealization (x : R) :
    Realization (PolynomialJets.jetBridge x) MechanismSyntax.coefficientProfile where
  interpretation := coefficientInterpretation x
  structureEquiv := Equiv.refl _
  expressionEquiv := Equiv.refl _
  evaluates := fun _ => rfl

def coefficientRealization (x : ℝ) :
    Realization (ProfileTransferCases.coefficientBridge x) MechanismSyntax.coefficientProfile where
  interpretation := coefficientInterpretation x
  structureEquiv := Equiv.refl _
  expressionEquiv := Equiv.refl _
  evaluates := fun _ => rfl

/-- Keep the actual algebra and evaluation, and switch only the extraction
operation from the epsilon coordinate to the scalar coordinate. -/
def valueInterpretation (x : R) : Interpretation .coefficient where
  carriers := (coefficientInterpretation x).carriers
  symbols := fun s => match s with
    | .coefficient => fun (a : DualNumber R) => a.fst
    | .point => x
    | .embed => TrivSqZeroExt.inl
    | .add => fun (a b : DualNumber R) => a + b
    | .polynomialEval => fun (a : DualNumber R) (p : R[X]) => aeval a p

theorem value_program_eval (x : R) :
    coefficientProgram.eval (valueInterpretation x) (Environment.empty _) DualNumber.eps =
      (fun p : R[X] => p.eval x) := by
  funext p
  exact PolynomialJets.standard_part_value p x

theorem wrong_extraction_control (x : ℝ) :
    ¬ ProfileAcceptedAnswer (PolynomialJets.jetProfile x) ()
      (coefficientProgram.eval (valueInterpretation x) (Environment.empty _) DualNumber.eps) := by
  rw [value_program_eval]
  exact PolynomialJets.identity_coefficient_is_not_derivative x

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

def invariantInterpretation : Interpretation.{max u v} .invariant where
  carriers
    | .promoted => ULift.{u} L
    | .automorphism => ULift.{max u v} (L ≃ₐ[K] L)
  symbols
    | .action => fun σ a => ULift.up (σ.down a.down)
    | .orbitSum => fun f => ULift.up (∑ σ : L ≃ₐ[K] L, (f (ULift.up σ)).down)
    | .orbitProduct => fun f => ULift.up (∏ σ : L ≃ₐ[K] L, (f (ULift.up σ)).down)

omit [IsGalois K L] in
theorem invariant_program_eval (U : L) :
    invariantProgram.eval (invariantInterpretation (K := K) (L := L))
      (Environment.empty _) (ULift.up U) =
      (ULift.up (∑ σ : L ≃ₐ[K] L, σ U), ULift.up (∏ σ : L ≃ₐ[K] L, σ U)) := rfl

def invariantRealization (p : K[X]) (α : L) :
    Realization (ProfileTransferCases.invariantBridge p α) MechanismSyntax.invariantProfile where
  interpretation := invariantInterpretation (K := K) (L := L)
  structureEquiv := Equiv.ulift.symm
  expressionEquiv := Equiv.prodCongr Equiv.ulift.symm Equiv.ulift.symm
  evaluates := fun _ => rfl

def invariantRawRealization (p : K[X]) (α : L) :
    Realization (GaloisRoots.invariantBridge p α) MechanismSyntax.invariantProfile where
  interpretation := invariantInterpretation (K := K) (L := L)
  structureEquiv := Equiv.ulift.symm
  expressionEquiv := Equiv.prodCongr Equiv.ulift.symm Equiv.ulift.symm
  evaluates := fun _ => rfl

variable {k : Type w} [Field k] {V : Type z} {E : Type q}

/-- Function types are transported in both domain and codomain. -/
def liftFunctionEquiv {A : Type u} {B : Type v} :
    (A → B) ≃ (ULift.{w} A → ULift.{z} B) where
  toFun := fun f a => ULift.up (f a.down)
  invFun := fun f a => (f (ULift.up a)).down
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def obstructionInterpretation (G : GraphCohomology.Graph V E) :
    Interpretation.{max z q w} .obstruction where
  carriers
    | .cochain => ULift.{max z q w} (GraphCohomology.Cochain E k)
    | .obstruction => ULift.{max z q w} (GraphCohomology.Obstruction G k)
    | .cycle => ULift.{max z q w} (GraphCohomology.Cycle G k)
    | .base => ULift.{max z q w} k
  symbols
    | .quotient => fun a => ULift.up (GraphCohomology.classOf (k := k) G a.down)
    | .period => fun γ a => ULift.up (GraphCohomology.period γ.down a.down)

theorem obstruction_program_eval (G : GraphCohomology.Graph V E)
    (U : GraphCohomology.Cochain E k) :
    obstructionProgram.eval (obstructionInterpretation (k := k) G)
      (Environment.empty _) (ULift.up U) =
      (ULift.up (GraphCohomology.classOf (k := k) G U),
        fun γ => ULift.up (GraphCohomology.period γ.down U)) := rfl

def obstructionRealization (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) :
    Realization (ProfileTransferCases.obstructionBridge (k := k) G a)
      MechanismSyntax.obstructionProfile where
  interpretation := obstructionInterpretation (k := k) G
  structureEquiv := Equiv.ulift.symm
  expressionEquiv := Equiv.prodCongr Equiv.ulift.symm liftFunctionEquiv
  evaluates := fun _ => rfl

def obstructionRawRealization (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) :
    Realization (GraphCohomology.obstructionBridge (k := k) G a)
      MechanismSyntax.obstructionProfile where
  interpretation := obstructionInterpretation (k := k) G
  structureEquiv := Equiv.ulift.symm
  expressionEquiv := Equiv.prodCongr Equiv.ulift.symm liftFunctionEquiv
  evaluates := fun _ => rfl

def fourCertified : CertifiedRealization
    (ProfileTransferCases.rootSchema.bridge ProfileErasure.fourMaterial)
    (canonicalRegistry .root) Cases.Imaginary.quarterTurn
    (ProfileErasure.rootReturn ProfileErasure.fourMaterial) :=
  ⟨rootRealization _, rfl, ProfileTransferCases.fourInstance.certificate⟩

def eightCertified : CertifiedRealization
    (ProfileTransferCases.rootSchema.bridge ProfileErasure.eightMaterial)
    (canonicalRegistry .root) Cases.MinimalityControls.advance8
    (ProfileErasure.rootReturn ProfileErasure.eightMaterial) :=
  ⟨rootRealization _, rfl, ProfileTransferCases.eightInstance.certificate⟩

/-- Equal erasures now retain the root-composite body itself, including its
exponent, rather than only a shared abstract constructor symbol. -/
theorem root_body_nonidentity :
    erase ⟨canonicalRegistry .root, fourCertified.realization.instance Cases.Imaginary.quarterTurn⟩ =
      erase ⟨canonicalRegistry .root, eightCertified.realization.instance Cases.MinimalityControls.advance8⟩ ∧
    ¬ Nonempty (Cases.Imaginary.C4 ≃ Fin 8) ∧
    RepresentationSAU (ProfileTransferCases.rootSchema.bridge ProfileErasure.fourMaterial)
      Cases.Imaginary.quarterTurn (ProfileErasure.rootReturn ProfileErasure.fourMaterial) ∧
    RepresentationSAU (ProfileTransferCases.rootSchema.bridge ProfileErasure.eightMaterial)
      Cases.MinimalityControls.advance8 (ProfileErasure.rootReturn ProfileErasure.eightMaterial) :=
  ⟨rfl, ProfileErasure.four_eight_not_isomorphic,
    ⟨fourCertified.certificate⟩, ⟨eightCertified.certificate⟩⟩

/-- Concrete inhabitation includes a presentation of each actual expression
body, the exact original six-field certificate, the real Q(sqrt(2)) root and
an actual rational triangle period. The coefficient point is arbitrary. -/
theorem canonical_profiles_inhabited (x : ℝ) :
    Nonempty (CertifiedRealization.{0} (updateRepresentation ImaginaryDefinitions.literalContext)
      (canonicalRegistry .root) ImaginaryDefinitions.quarterTurn ImaginaryDefinitions.rootAnswer) ∧
    Nonempty (CertifiedRealization.{0} (PolynomialJets.jetBridge x)
      (canonicalRegistry .coefficient) DualNumber.eps (PolynomialJets.derivativeAnswer x)) ∧
    (∃ α : GaloisRoots.SqrtTwo.RealExtension,
      Nonempty (CertifiedRealization.{0} (GaloisRoots.invariantBridge GaloisRoots.SqrtTwo.polynomial α)
        (canonicalRegistry .invariant) α (GaloisRoots.invariantReturn (K := ℚ) α))) ∧
    (∃ γ : GraphCohomology.Cycle GraphCohomology.triangle ℚ,
      Nonempty (CertifiedRealization.{0} (GraphCohomology.obstructionBridge GraphCohomology.triangle
        (GraphCohomology.triangleWitness (k := ℚ))) (canonicalRegistry .obstruction)
        (GraphCohomology.triangleWitness (k := ℚ)) (.inr γ))) := by
  obtain ⟨W, _⟩ := CrossCaseCertificates.concrete_vector_exists x
  exact ⟨⟨⟨literalRootRealization, rfl,
      updateRepresentationCertificate W.imaginaryCertificate⟩⟩,
    ⟨⟨coefficientRawRealization x, rfl, W.calculusCertificate⟩⟩,
    ⟨W.root, ⟨⟨invariantRawRealization _ _, rfl, W.galoisCertificate⟩⟩⟩,
    ⟨W.cycle, ⟨⟨obstructionRawRealization _ _, rfl, W.cohomologyCertificate⟩⟩⟩⟩

end SixBirdsSAU.Domain.MechanismSyntaxCases
