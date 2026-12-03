import SixBirdsSAU.Domain.PolynomialJets

namespace SixBirdsSAU.Domain.PolynomialJets

open Framework Polynomial TrivSqZeroExt

variable {R : Type u} [CommRing R] [Nontrivial R]

noncomputable def derivativeAnswer (x : R) : R[X] → R := fun p => p.derivative.eval x

def jetProfile (x : R) : LowerProblemProfile where
  LowerTheory := R
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => R → R
  Answer := fun _ => R[X] → R
  Defect := fun _ => Prop
  lowerDefect := fun _ m => ∀ p : R[X], m (p.eval x) = p.derivative.eval x
  answerDefect := fun _ a => ∀ p, a p = p.derivative.eval x
  lowerEvaluation := fun _ condition => condition
  visibleOrBridged := fun _ a => ∀ p, a p = (jet x p).snd
  sourcePolicy := fun _ _ => (DualNumber.eps : DualNumber R) ^ 2 = 0
  auditPolicy := fun _ _ => ∀ p : R[X], (jet x p).fst = p.eval x
  lowerNonclaims := fun _ a =>
    (DualNumber.eps : DualNumber R) ∉ Set.range (algebraMap R (DualNumber R)) ∧
      ¬ ∃ m : R → R, ∀ p : R[X], m (p.eval x) = a p

theorem derivative_answer_accepted (x : R) :
    ProfileAcceptedAnswer (jetProfile x) () (derivativeAnswer x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (coefficient_derivative p x).symm
  · intro _
    rfl
  · exact higher_terms_vanish 2 (by omega)
  · exact fun p => standard_part_value p x
  · exact ⟨epsilon_not_scalar, derivative_not_value_factor x⟩

inductive JetClaim where
  | coefficientRecoversDerivative
  | epsilonIsScalar
  | derivativeFromValueAlone
  deriving DecidableEq

inductive JetSource where
  | squareZeroAlgebra
  | polynomialEvaluation
  | coefficientChannel
  deriving DecidableEq

noncomputable def jetBridge (x : R) : RepresentationContext (jetProfile x) () := by
  classical
  exact {
    State := R[X]
    Old := R
    New := DualNumber R
    Structure := DualNumber R
    Expression := R[X] → R
    Claim := JetClaim
    Source := JetSource
    oldView := fun p => p.eval x
    newView := jet x
    expression := fun U p => (aeval (inl x + U) p).snd
    lowerRepresentable := fun U => U ∈ Set.range (algebraMap R (DualNumber R))
    returns := fun expression answer => expression = answer
    available := fun c => match c with
      | .coefficientRecoversDerivative => ∀ p : R[X], (jet x p).snd = p.derivative.eval x
      | .epsilonIsScalar => False
      | .derivativeFromValueAlone => False
    permitted := fun c => c = .coefficientRecoversDerivative
    claimed := fun _ _ c => c = .coefficientRecoversDerivative
    declaredSources := fun _ => True
    usedSources := fun _ _ _ => True
    admissible := fun U => U = DualNumber.eps
    gate := fun _ answer => if (∀ p, answer p = p.derivative.eval x) then .pass else .fail }

omit [Nontrivial R] in
theorem jet_audit_passes (x : R) :
    (jetBridge x).AuditPasses DualNumber.eps (derivativeAnswer x) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [jetBridge, derivativeAnswer]
  · intro c claimed
    change c = .coefficientRecoversDerivative at claimed
    subst c
    exact fun p => coefficient_derivative p x
  · intro _ _
    trivial
  · intro c claimed
    exact claimed

def jetCertificate (x : R) :
    RepresentationProofPackage (jetBridge x) DualNumber.eps (derivativeAnswer x) where
  saturation := value_only_saturated x
  strictness := jet_strict x
  nonDescent := epsilon_not_scalar
  auditedDescent := ⟨by
      funext p
      change (aeval (point x 1) p).snd = p.derivative.eval x
      exact coefficient_derivative p x,
    derivative_answer_accepted x, jet_audit_passes x⟩
  resolution := derivative_answer_accepted x
  audit := jet_audit_passes x

theorem jet_sau (x : R) :
    RepresentationSAU (jetBridge x) DualNumber.eps (derivativeAnswer x) := by
  refine ⟨?_⟩
  exact jetCertificate x

theorem coefficient_descent_useful (x : R) :
    ProfileSaturated (jetProfile x) () ∧
    ProfileAcceptedAnswer (jetProfile x) () (derivativeAnswer x) ∧
    Strict (fun p : R[X] => p.eval x) (jet x) ∧
    (DualNumber.eps : DualNumber R) ∉ Set.range (algebraMap R (DualNumber R)) ∧
    ¬ ∃ m : R → R, ∀ p : R[X], m (p.eval x) = derivativeAnswer x p := by
  obtain ⟨sat, accepted, strict, nonDescent, _⟩ := representation_soundness (jetCertificate x)
  exact ⟨sat, accepted, strict, nonDescent, derivative_not_value_factor x⟩

omit [Nontrivial R] in
theorem zero_direction_has_no_certificate (x : R) (a : R[X] → R) :
    ¬ RepresentationSAU (jetBridge x) (0 : DualNumber R) a := by
  rintro ⟨certificate⟩
  exact certificate.nonDescent ⟨0, map_zero (algebraMap R (DualNumber R))⟩

theorem identity_coefficient_is_not_derivative (x : R) :
    ¬ ProfileAcceptedAnswer (jetProfile x) () (fun p : R[X] => p.eval x) := by
  intro accepted
  have h := accepted.2.1 (1 : R[X])
  simp at h

end SixBirdsSAU.Domain.PolynomialJets
