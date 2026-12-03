import SixBirdsSAU.Framework.ProfileSyntax
import SixBirdsSAU.Domain.ProfileTransferCases

/-!
The material-free six-obligation syntax has actual root/composite, coefficient,
invariant and obstruction interpretations. Equality of this common obligation
core does not identify the domain-specific selected-expression mechanisms.

Two certified root/composite instances erase to the identical nine-role syntax
while their carriers have different cardinalities. Genuine operation and
comparison-domain ablations fail interpreted non-descent and strictness.
-/

noncomputable section
namespace SixBirdsSAU.Domain.ProfileSyntaxCases

open Framework Framework.ProfileSyntax Framework.ProfileTransfer Polynomial

def certifiedSyntax (S : Schema) (C : CertifiedInstance S) : Instance representationSkeleton :=
  contextInstance (S.bridge C.material) (S.promoted C.material) (S.answer C.material)

theorem certified_syntax_validated (S : Schema) (C : CertifiedInstance S) :
    Validated (certifiedSyntax S C).interpretation :=
  certificate_validates_syntax _ _ _ C.certificate

theorem certified_syntax_instance_validated (S : Schema) (C : CertifiedInstance S) :
    (certifiedSyntax S C).Validated :=
  (representation_instance_validated_iff _).mpr (certified_syntax_validated S C)

def fourSyntax : Instance representationSkeleton :=
  certifiedSyntax ProfileTransferCases.rootSchema ProfileTransferCases.fourInstance

def eightSyntax : Instance representationSkeleton :=
  certifiedSyntax ProfileTransferCases.rootSchema ProfileTransferCases.eightInstance

/-- Actual same-profile, independently validated realizations with nonisomorphic
carriers. The retained syntax contains no C4, Fin 8 or Y3 material data. -/
theorem profile_not_object_identity :
    erase ⟨representationSkeleton, fourSyntax⟩ = erase ⟨representationSkeleton, eightSyntax⟩ ∧
    TypedProfile.SameTemplate ProfileErasure.fourInstance.raw ProfileErasure.eightInstance.raw ∧
    fourSyntax.Validated ∧ eightSyntax.Validated ∧
    ¬ Nonempty (Cases.Imaginary.C4 ≃ Fin 8) ∧
    (¬ ExactUpdateDescends Cases.Imaginary.realShadow Cases.Imaginary.quarterTurn) ∧
    (¬ ExactUpdateDescends Cases.MinimalityControls.shadow8 Cases.MinimalityControls.advance8) := by
  have fourChecked := certified_syntax_instance_validated
    ProfileTransferCases.rootSchema ProfileTransferCases.fourInstance
  have eightChecked := certified_syntax_instance_validated
    ProfileTransferCases.rootSchema ProfileTransferCases.eightInstance
  exact ⟨rfl, rfl, fourChecked, eightChecked, ProfileErasure.four_eight_not_isomorphic,
    Cases.Imaginary.lem_imag_G_nondescends, Cases.MinimalityControls.advance8_nondescends⟩

theorem literal_imaginary_syntax_validated :
    Validated (certifiedSyntax ProfileTransferCases.imaginarySchema
      ProfileTransferCases.imaginaryInstance).interpretation :=
  certified_syntax_validated _ _

theorem coefficient_syntax_validated (x : ℝ) :
    Validated (certifiedSyntax ProfileTransferCases.coefficientSchema
      (ProfileTransferCases.coefficientInstance x)).interpretation :=
  certified_syntax_validated _ _

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem invariant_syntax_validated (p : K[X]) (irreducible : Irreducible p)
    (degree : 1 < p.natDegree) (α β : L) (rootα : aeval α p = 0)
    (rootβ : aeval β p = 0) (different : α ≠ β) :
    Validated (certifiedSyntax (ProfileTransferCases.invariantSchema (K := K) (L := L))
      (ProfileTransferCases.invariantInstance p irreducible degree α β rootα rootβ different)).interpretation :=
  certified_syntax_validated _ _

variable {k : Type w} [Field k] {V : Type z} {E : Type q}

theorem obstruction_syntax_validated (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (γ : GraphCohomology.Cycle G k)
    (nonzero : GraphCohomology.period γ a ≠ 0) :
    Validated (certifiedSyntax (ProfileTransferCases.obstructionSchema (k := k) G)
      (ProfileTransferCases.obstructionInstance G a γ nonzero)).interpretation :=
  certified_syntax_validated _ _

/-- The identity operation cannot pass by reusing the same erased grammar. -/
theorem identity_syntax_unvalidated :
    ¬ Validated (contextInterpretation
      (ProfileTransferCases.rootSchema.bridge ProfileTransferCases.identityMaterial)
      (ProfileTransferCases.rootSchema.promoted ProfileTransferCases.identityMaterial)
      (ProfileTransferCases.rootSchema.answer ProfileTransferCases.identityMaterial)) := by
  apply target_failure_blocks_syntax _ _ _ .nonDescent
  intro hidden
  exact hidden ⟨id, fun _ => rfl⟩

/-- Truth of all mathematical formulas does not populate an empty submission. -/
theorem empty_eight_syntax_submission_control :
    Validated eightSyntax.interpretation ∧
    ¬ (encodeSubmission
      (ProfileTransferCases.rootSchema.bridge ProfileTransferCases.eightInstance.material)
      (ProfileTransferCases.rootSchema.promoted ProfileTransferCases.eightInstance.material)
      (ProfileTransferCases.rootSchema.answer ProfileTransferCases.eightInstance.material)
      (emptySubmission _ _ _)).Validated :=
  ⟨certified_syntax_validated _ _, empty_submission_unvalidated _ _ _⟩

/-- Restrict only the comparison carrier; every hidden structure, selected
expression, return and audit policy is retained literally. -/
def restrictComparison {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) {Z : Type r} (embedding : Z → B.State) :
    RepresentationContext P p where
  State := Z
  Old := B.Old
  New := B.New
  Structure := B.Structure
  Expression := B.Expression
  Claim := B.Claim
  Source := B.Source
  oldView := B.oldView ∘ embedding
  newView := B.newView ∘ embedding
  expression := B.expression
  lowerRepresentable := B.lowerRepresentable
  returns := B.returns
  available := B.available
  permitted := B.permitted
  claimed := B.claimed
  declaredSources := B.declaredSources
  usedSources := B.usedSources
  admissible := B.admissible
  gate := B.gate

def constantComparison (x : ℝ) :
    RepresentationContext (ProfileTransferCases.coefficientProfile x) () :=
  restrictComparison (ProfileTransferCases.coefficientBridge x) (C : ℝ → ℝ[X])

theorem constant_comparison_non_strict (x : ℝ) :
    ¬ Strict (constantComparison x).oldView (constantComparison x).newView := by
  rintro ⟨a, b, same, different⟩
  have equal : a = b := by simpa [constantComparison, restrictComparison,
    ProfileTransferCases.coefficientBridge, reprofile, PolynomialJets.jetBridge,
    Function.comp_def] using same
  exact different (congrArg (constantComparison x).newView equal)

/-- Actual coefficient-expression data retains all other five fields after
comparison restriction to the embedded real constants, but strictness fails.
This supplies a restriction control, not an asserted construction of a smallest
generated core. Such a construction must also retain its comparison witness. -/
theorem comparison_restriction_control (x : ℝ) :
    ProfileSaturated (ProfileTransferCases.coefficientProfile x) () ∧
    (¬ (constantComparison x).lowerRepresentable DualNumber.eps) ∧
    (constantComparison x).AuditedReturn DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
    ProfileAcceptedAnswer (ProfileTransferCases.coefficientProfile x) () (PolynomialJets.derivativeAnswer x) ∧
    (constantComparison x).AuditPasses DualNumber.eps (PolynomialJets.derivativeAnswer x) ∧
    (¬ Validated (contextInterpretation (constantComparison x)
      DualNumber.eps (PolynomialJets.derivativeAnswer x))) := by
  have W := (ProfileTransferCases.coefficientInstance x).certificate
  refine ⟨W.saturation, W.nonDescent, W.auditedDescent, W.resolution, W.audit, ?_⟩
  exact non_strict_target_blocks_syntax _ _ _ (constant_comparison_non_strict x)

/-- Every selected constructor, including a projection, needs the actual six
same-data conditions. This applies to arbitrary representation constructors,
so its scope is stronger than the source's projection-only prerequisite. -/
theorem projection_not_automatically_useful {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) :
    RepresentationSAU B U a ↔
    ProfileSaturated P p ∧ Strict B.oldView B.newView ∧ ¬ B.lowerRepresentable U ∧
    B.AuditedReturn U a ∧ ProfileAcceptedAnswer P p a ∧ B.AuditPasses U a := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.saturation, W.strictness, W.nonDescent, W.auditedDescent, W.resolution, W.audit⟩
  · rintro ⟨saturation, strictness, hidden, descended, resolution, audit⟩
    exact ⟨⟨saturation, strictness, hidden, descended, resolution, audit⟩⟩

/-- An actual graph quotient has a descended zero class and an accepted
positive answer, while the passing zero potential prevents strict SAU use.
Projection existence and ordinary resolution therefore do not supply a
strictness/saturation/non-descent certificate. -/
theorem zero_graph_projection_control (G : GraphCohomology.Graph V E) :
    GraphCohomology.classOf (k := k) G (0 : GraphCohomology.Cochain E k) = 0 ∧
    (ProfileTransferCases.obstructionBridge (k := k) G 0).returns
      ((ProfileTransferCases.obstructionBridge (k := k) G 0).expression
        (0 : GraphCohomology.Cochain E k))
      (.inl (0 : GraphCohomology.Potential V k)) ∧
    ProfileAcceptedAnswer (GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G)
      (0 : GraphCohomology.Cochain E k) (.inl (0 : GraphCohomology.Potential V k)) ∧
    ¬ RepresentationSAU (ProfileTransferCases.obstructionBridge (k := k) G 0)
      (0 : GraphCohomology.Cochain E k) (.inl (0 : GraphCohomology.Potential V k)) := by
  have exactness := (GraphCohomology.coboundary (k := k) G).map_zero
  have zeroClass := (GraphCohomology.class_zero_iff_exact G
    (0 : GraphCohomology.Cochain E k)).mpr ⟨0, exactness⟩
  refine ⟨zeroClass, ?_, ?_, ?_⟩
  · change GraphCohomology.classOf (k := k) G 0 = GraphCohomology.classOf (k := k) G 0 ∧
      GraphCohomology.classOf (k := k) G 0 = 0 ∧
      GraphCohomology.coboundary (k := k) G 0 = 0
    exact ⟨rfl, zeroClass, exactness⟩
  · exact (GraphCohomology.ProblemDefinitions.descent_answer_accepted_iff G
      (0 : GraphCohomology.Cochain E k) (.inl (0 : GraphCohomology.Potential V k))).mpr exactness
  · rintro ⟨W⟩
    apply W.saturation (0 : GraphCohomology.Potential V k)
    apply (GraphCohomology.ProblemDefinitions.potential_defect_zero_iff G 0 0).mpr
    exact exactness

end SixBirdsSAU.Domain.ProfileSyntaxCases
