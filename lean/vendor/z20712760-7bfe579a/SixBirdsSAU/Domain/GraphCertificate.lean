import SixBirdsSAU.Domain.GraphCohomology

namespace SixBirdsSAU.Domain.GraphCohomology

open Framework

variable {k : Type w} [Field k] {V : Type u} {E : Type v}

abbrev DescentAnswer (G : Graph V E) (k : Type w) [Field k] :=
  Potential V k ⊕ Cycle G k

def answerPasses (G : Graph V E) (a : Cochain E k) : DescentAnswer G k → Prop
  | .inl φ => coboundary (k := k) G φ = a
  | .inr γ => period γ a ≠ 0

def answerScope (G : Graph V E) (a : Cochain E k) : DescentAnswer G k → Prop
  | .inl φ => coboundary (k := k) G φ = a
  | .inr _ => ¬ ∃ φ, coboundary (k := k) G φ = a

def descentProfile (G : Graph V E) : LowerProblemProfile where
  LowerTheory := Potential V k
  Instrument := Unit
  Problem := Cochain E k
  Candidate := fun _ => Potential V k
  Answer := fun _ => DescentAnswer G k
  Defect := fun _ => Prop
  lowerDefect := fun a φ => coboundary (k := k) G φ = a
  answerDefect := answerPasses G
  lowerEvaluation := fun _ condition => condition
  visibleOrBridged := fun _ _ => True
  sourcePolicy := answerPasses G
  auditPolicy := answerPasses G
  lowerNonclaims := answerScope G

theorem obstruction_saturates (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) : ProfileSaturated (descentProfile (k := k) G) a := by
  intro φ passes
  exact nonzero ((class_zero_iff_exact G a).mpr ⟨φ, passes⟩)

theorem negative_answer_accepted (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (nonzero : period γ a ≠ 0) :
    ProfileAcceptedAnswer (descentProfile (k := k) G) a (.inr γ) :=
  ⟨True.intro, nonzero, nonzero, nonzero, period_obstruction G a γ nonzero⟩

theorem positive_answer_accepted (G : Graph V E) (φ : Potential V k) :
    ProfileAcceptedAnswer (descentProfile (k := k) G) (coboundary (k := k) G φ) (.inl φ) :=
  ⟨True.intro, rfl, rfl, rfl, rfl⟩

inductive DescentClaim where
  | thisDatumExact
  | thisDatumNonexact
  | allLocalDataExact
  deriving DecidableEq

inductive DescentSource where
  | potentialCoboundary
  | exactQuotient
  | closedCyclePeriod
  deriving DecidableEq

def scopedClaim : DescentAnswer G k → DescentClaim → Prop
  | .inl _, c => c = .thisDatumExact
  | .inr _, c => c = .thisDatumNonexact

/-- The instrument admits a proved fixed-datum claim and blocks a universal overread. -/
def availableClaim (G : Graph V E) (a : Cochain E k) : DescentClaim → Prop
  | .thisDatumExact => ∃ φ, coboundary (k := k) G φ = a
  | .thisDatumNonexact => ¬ ∃ φ, coboundary (k := k) G φ = a
  | .allLocalDataExact => False

noncomputable def obstructionBridge (G : Graph V E) (a : Cochain E k) :
    RepresentationContext (descentProfile (k := k) G) a := by
  classical
  exact {
    State := Cochain E k
    Old := Unit
    New := Obstruction G k
    Structure := Cochain E k
    Expression := Obstruction G k × (Cycle G k → k)
    Claim := DescentClaim
    Source := DescentSource
    oldView := fun _ => ()
    newView := classOf (k := k) G
    expression := fun U => (classOf (k := k) G U, fun γ => period γ U)
    lowerRepresentable := fun U => ∃ φ, coboundary (k := k) G φ = U
    returns := fun expression answer =>
      expression.1 = classOf (k := k) G a ∧
      match answer with
      | .inl φ => expression.1 = 0 ∧ coboundary (k := k) G φ = a
      | .inr γ => expression.2 γ ≠ 0
    available := availableClaim G a
    permitted := fun c => c ≠ .allLocalDataExact
    claimed := fun _ answer => scopedClaim answer
    declaredSources := fun _ => True
    usedSources := fun _ _ _ => True
    admissible := fun U => U = a
    gate := fun _ answer => if answerPasses G a answer then .pass else .fail }

theorem negative_audit_passes (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (nonzero : period γ a ≠ 0) :
    (obstructionBridge G a).AuditPasses a (.inr γ) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [obstructionBridge, answerPasses, nonzero]
  · intro c claimed
    change c = .thisDatumNonexact at claimed
    subst c
    exact period_obstruction G a γ nonzero
  · intro _ _
    trivial
  · intro c claimed
    change c = .thisDatumNonexact at claimed
    subst c
    change DescentClaim.thisDatumNonexact ≠ DescentClaim.allLocalDataExact
    decide

def obstructionCertificate (G : Graph V E) (a : Cochain E k) (γ : Cycle G k)
    (nonzero : period γ a ≠ 0) :
    RepresentationProofPackage (obstructionBridge G a) a (.inr γ) where
  saturation := obstruction_saturates G a ((class_nonzero_iff_period G a).mpr ⟨γ, nonzero⟩)
  strictness := strict_class_interface G a ((class_nonzero_iff_period G a).mpr ⟨γ, nonzero⟩)
  nonDescent := period_obstruction G a γ nonzero
  auditedDescent :=
    ⟨⟨rfl, nonzero⟩, negative_answer_accepted G a γ nonzero, negative_audit_passes G a γ nonzero⟩
  resolution := negative_answer_accepted G a γ nonzero
  audit := negative_audit_passes G a γ nonzero

theorem graph_obstruction_sau (G : Graph V E) (a : Cochain E k)
    (nonzero : classOf (k := k) G a ≠ 0) :
    ∃ answer, RepresentationSAU (obstructionBridge G a) a answer := by
  obtain ⟨γ, periodNonzero⟩ := nonzero_class_has_period G a nonzero
  exact ⟨.inr γ, ⟨obstructionCertificate G a γ periodNonzero⟩⟩

theorem exact_instance_not_saturated (G : Graph V E) (φ : Potential V k) :
    ¬ ProfileSaturated (descentProfile (k := k) G) (coboundary (k := k) G φ) := by
  intro saturated
  exact saturated φ rfl

theorem exact_instance_has_no_strict_certificate (G : Graph V E) (φ : Potential V k) :
    ¬ ∃ answer, RepresentationSAU (obstructionBridge G (coboundary (k := k) G φ))
      (coboundary (k := k) G φ) answer := by
  rintro ⟨_, ⟨certificate⟩⟩
  exact exact_instance_not_saturated G φ certificate.saturation

end SixBirdsSAU.Domain.GraphCohomology
