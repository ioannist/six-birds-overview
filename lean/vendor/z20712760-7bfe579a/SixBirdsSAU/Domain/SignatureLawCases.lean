import SixBirdsSAU.Domain.SignatureSyntaxCases

/-!
A primitive extension beyond the four fixed signatures declares an additive
zero operation and its actual typed right-zero law. The original polynomial
family is realized using that law. Giving the zero slot epsilon keeps all types
but fails the law and the declared constructor equation. This distinguishes
operation typing from mathematical applicability.
-/

noncomputable section
namespace SixBirdsSAU.Domain.SignatureLawCases

open Framework Framework.SignatureSyntax Framework.SignaturePresentation Polynomial

def signature : Signature :=
  ⟨3, [.atom (0 : Fin 3), .arrow (.atom (0 : Fin 3)) (.atom (1 : Fin 3)),
    .arrow (.atom (1 : Fin 3)) (.arrow (.atom (1 : Fin 3)) (.atom (1 : Fin 3))),
    .arrow (.atom (1 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (1 : Fin 3))),
    .arrow (.atom (1 : Fin 3)) (.atom (0 : Fin 3)), .atom (1 : Fin 3)]⟩

def rightZero : Equation signature :=
  ⟨[.atom (1 : Fin 3)], .atom (1 : Fin 3),
    .apply (.apply (Term.primitive (Sig := signature) (2 : Fin 6)) (.variable .here))
      (Term.primitive (Sig := signature) (5 : Fin 6)), .variable .here⟩

def theory : SignatureSyntax.Theory := ⟨signature, [rightZero]⟩

def formed : Term signature [.atom (1 : Fin 3)] (.atom (1 : Fin 3)) :=
  .apply (.apply (Term.primitive (Sig := signature) (2 : Fin 6))
    (.apply (Term.primitive (Sig := signature) (1 : Fin 6))
      (Term.primitive (Sig := signature) (0 : Fin 6)))) (.variable .here)

def baseProgram : Term signature []
    (.arrow (.atom (1 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3)))) :=
  .lambda (.lambda (.apply (Term.primitive (Sig := signature) (4 : Fin 6))
    (.apply (.apply (Term.primitive (Sig := signature) (3 : Fin 6))
      (formed.rename (fun _ => Variable.there))) (.variable .here))))

def program : Term signature []
    (.arrow (.atom (1 : Fin 3)) (.arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3)))) :=
  .lambda (.lambda (.apply (Term.primitive (Sig := signature) (4 : Fin 6))
    (.apply (.apply (Term.primitive (Sig := signature) (3 : Fin 6))
      (.apply (.apply (Term.primitive (Sig := signature) (2 : Fin 6))
        (formed.rename (fun _ => Variable.there)))
        (Term.primitive (Sig := signature) (5 : Fin 6)))) (.variable .here))))

def profile : SignatureSyntax.Profile signature :=
  ⟨ProfileSyntax.representationSkeleton,
    ⟨.atom (1 : Fin 3), .arrow (.atom (2 : Fin 3)) (.atom (0 : Fin 3)), program⟩⟩

theorem program_from_law (I : Interpretation signature) (law : rightZero.Holds I) :
    program.eval I (Environment.empty I) = baseProgram.eval I (Environment.empty I) := by
  funext eta p
  let value := formed.eval I ((Environment.empty I).extend (Sig := signature)
    (t := .atom (1 : Fin 3)) eta)
  have equal := law ((Environment.empty I).extend (Sig := signature)
    (t := .atom (1 : Fin 3)) value)
  change I.primitives (2 : Fin 6) value (I.primitives (5 : Fin 6)) = value at equal
  change I.primitives (4 : Fin 6) (I.primitives (3 : Fin 6) (I.primitives (2 : Fin 6) value (I.primitives (5 : Fin 6))) p) =
    I.primitives (4 : Fin 6) (I.primitives (3 : Fin 6) value p)
  rw [equal]

variable {R : Type u} [CommRing R]

def interpretation (x : R) (extra : DualNumber R) : Interpretation signature where
  carriers := ![R, DualNumber R, R[X]]
  primitives := Fin.cases x (Fin.cases TrivSqZeroExt.inl
    (Fin.cases (fun (a b : DualNumber R) => a + b)
      (Fin.cases (fun (a : DualNumber R) (p : R[X]) => aeval a p)
        (Fin.cases (fun (a : DualNumber R) => a.snd)
          (Fin.cases extra (fun i => Fin.elim0 i))))))

theorem actual_right_zero (x : R) : rightZero.Holds (interpretation x 0) := by
  intro env
  let value : DualNumber R := env (.atom (1 : Fin 3)) .here
  change value + (0 : DualNumber R) = value
  exact add_zero value

theorem actual_model (x : R) : theory.Models (interpretation x 0) := by
  intro law member
  have equal : law = rightZero := by simpa [theory] using member
  subst law
  exact actual_right_zero x

theorem original_constructor (x : R) (eta : DualNumber R) :
    program.eval (interpretation x 0) (Environment.empty _) eta =
      (PolynomialJets.jetBridge x).expression eta := by
  rw [program_from_law _ (actual_right_zero x)]
  rfl

def realization (x : ℝ) : Realization (ProfileTransferCases.coefficientBridge x) profile :=
  ⟨interpretation x 0, Equiv.refl _, Equiv.refl _, original_constructor x⟩

def family : Family ProfileTransferCases.coefficientSchema profile := ⟨realization, rfl⟩

def certified (x : ℝ) : CertifiedRealization (ProfileTransferCases.coefficientBridge x) profile
    DualNumber.eps (PolynomialJets.derivativeAnswer x) :=
  family.certified (ProfileTransferCases.coefficientInstance x)

theorem false_zero_law_control (x : ℝ) :
    ¬ rightZero.Holds (interpretation x DualNumber.eps) := by
  intro law
  have equal := law ((Environment.empty (interpretation x DualNumber.eps)).extend
    (Sig := signature) (t := .atom (1 : Fin 3)) (0 : DualNumber ℝ))
  change (0 : DualNumber ℝ) + DualNumber.eps = (0 : DualNumber ℝ) at equal
  have coordinates := congrArg (fun a : DualNumber ℝ => a.snd) equal
  change (0 : ℝ) + 1 = 0 at coordinates
  exact one_ne_zero ((zero_add (1 : ℝ)).symm.trans coordinates)

theorem false_zero_constructor_control (x : ℝ) :
    program.eval (interpretation x DualNumber.eps) (Environment.empty _)
      (0 : DualNumber ℝ) (X : ℝ[X]) ≠
    (ProfileTransferCases.coefficientBridge x).expression (0 : DualNumber ℝ) (X : ℝ[X]) := by
  change (aeval ((TrivSqZeroExt.inl x + (0 : DualNumber ℝ)) + DualNumber.eps) (X : ℝ[X])).snd ≠
    (aeval (TrivSqZeroExt.inl x + (0 : DualNumber ℝ)) (X : ℝ[X])).snd
  rw [Polynomial.aeval_X, Polynomial.aeval_X]
  change ((0 : ℝ) + 0) + 1 ≠ (0 : ℝ) + 0
  norm_num

end SixBirdsSAU.Domain.SignatureLawCases
