import SixBirdsSAU.Framework.ProfileTransfer
import SixBirdsSAU.Domain.ProfileErasure
import SixBirdsSAU.Domain.CrossCaseCertificates

/-!
Actual instances of the dependent representation templates. These are semantic
templates; their formulas retain the stated host fields/graphs. They are not
claimed to implement full symbolic erasure of all substrate constants.

The coefficient family is covered at every real point. The graph template
separately retains the actual cochain problem index: an obstructed datum is
covered, but the zero datum cannot have a saturated strict SAU certificate.
-/

noncomputable section
namespace SixBirdsSAU.Domain.ProfileTransferCases

open Framework Framework.ProfileTransfer Framework.DeclaredInstrumentJudgment Polynomial

/-- The literal real/complex case retains its original numerical problem and answer. -/
def imaginarySchema : Schema where
  Material := Unit
  profile := fun _ => ImaginaryDefinitions.literalProfile
  problem := fun _ => ()
  bridge := fun _ => updateRepresentation ImaginaryDefinitions.literalContext
  promoted := fun _ => ImaginaryDefinitions.quarterTurn
  answer := fun _ => ImaginaryDefinitions.rootAnswer

def imaginaryInstance : CertifiedInstance imaginarySchema :=
  ⟨(), updateRepresentationCertificate ImaginaryDefinitions.literalCertificate⟩

def rootSchema : Schema := fromUpdate ProfileErasure.rootSkeleton

def fourInstance : CertifiedInstance rootSchema := fromUpdateInstance ProfileErasure.fourInstance
def eightInstance : CertifiedInstance rootSchema := fromUpdateInstance ProfileErasure.eightInstance

def fourToEight : TransferPlan rootSchema := ⟨fourInstance, eightInstance.submitted⟩

theorem four_to_eight_validated : fourToEight.Validated :=
  submitted_certificate_validated eightInstance

theorem four_to_eight_licensed :
    DeclaredLicense (rootSchema.bridge eightInstance.material)
      (rootSchema.promoted eightInstance.material) (rootSchema.answer eightInstance.material) :=
  transfer_registered_license fourToEight four_to_eight_validated

theorem empty_eight_submission_control :
    RepresentationSAU (rootSchema.bridge eightInstance.material)
      (rootSchema.promoted eightInstance.material) (rootSchema.answer eightInstance.material) ∧
    ¬ (emptyTarget rootSchema eightInstance.material).Validated ∧
    (∀ Γ I, ¬ Claims (submissionContext (emptyTarget rootSchema eightInstance.material))
      Γ (rootSchema.bridge eightInstance.material) I .useful PaperClaimStatus.accepted) := by
  refine ⟨⟨eightInstance.certificate⟩, ?_, ?_⟩
  · apply missing_blocks_validation _ _ _
      (emptyTarget rootSchema eightInstance.material).submission .saturation
    rfl
  · intro Γ I
    exact invalid_name_transfer fourInstance eightInstance.material Γ I

/-- A genuine operation ablation preserves the carrier and shadow but removes non-descent. -/
def identityMaterial : ProfileErasure.RootMaterial :=
  ⟨Fin 8, Cases.MinimalityControls.shadow8, id⟩

theorem identity_material_unvalidated (C : RawInstance rootSchema)
    (sameMaterial : C.material = identityMaterial) : ¬ C.Validated := by
  intro checked
  obtain ⟨W⟩ := validated_target_certificate C checked
  have hidden := W.nonDescent
  rw [sameMaterial] at hidden
  exact hidden ⟨id, fun _ => rfl⟩

/-- Complete the source numerical value-only test to a candidate/answer profile. -/
def coefficientProfile (x : ℝ) : LowerProblemProfile := by
  classical
  exact {
    LowerTheory := ℝ
    Instrument := Unit
    Problem := Unit
    Candidate := fun _ => ℝ → ℝ
    Answer := fun _ => ℝ[X] → ℝ
    Defect := fun _ => ℕ
    lowerDefect := fun _ => (PolynomialJets.RealDefinitions.valueOnlyProblem x).defect
    answerDefect := fun _ a => if (∀ p, a p = p.derivative.eval x) then 0 else 1
    lowerEvaluation := fun _ d => d = 0
    visibleOrBridged := (PolynomialJets.jetProfile x).visibleOrBridged
    sourcePolicy := (PolynomialJets.jetProfile x).sourcePolicy
    auditPolicy := (PolynomialJets.jetProfile x).auditPolicy
    lowerNonclaims := (PolynomialJets.jetProfile x).lowerNonclaims }

def coefficientBridge (x : ℝ) : RepresentationContext (coefficientProfile x) () :=
  reprofile (PolynomialJets.jetBridge x) (coefficientProfile x) () id

theorem coefficient_saturated (x : ℝ) : ProfileSaturated (coefficientProfile x) () := by
  intro candidate passes
  change (PolynomialJets.RealDefinitions.valueOnlyProblem x).defect candidate = 0 at passes
  rw [PolynomialJets.RealDefinitions.value_only_defect_one] at passes
  cases passes

theorem coefficient_answer_accepted (x : ℝ) :
    ProfileAcceptedAnswer (coefficientProfile x) () (PolynomialJets.derivativeAnswer x) := by
  have old := PolynomialJets.derivative_answer_accepted x
  refine ⟨old.1, ?_, old.2.2.1, old.2.2.2.1, old.2.2.2.2⟩
  simp [AnswerPasses, EvalTheta0, coefficientProfile, PolynomialJets.derivativeAnswer]

def coefficientSchema : Schema where
  Material := ℝ
  profile := coefficientProfile
  problem := fun _ => ()
  bridge := coefficientBridge
  promoted := fun _ => DualNumber.eps
  answer := PolynomialJets.derivativeAnswer

def coefficientInstance (x : ℝ) : CertifiedInstance coefficientSchema :=
  ⟨x, reprofileCertificate (Q := coefficientProfile x) (q := ())
    (PolynomialJets.jetCertificate x) id
    (PolynomialJets.derivativeAnswer x) rfl (coefficient_saturated x) (coefficient_answer_accepted x)⟩

theorem all_real_point_problems_covered :
    Coverage [coefficientSchema] coefficientProfile (fun _ => ()) := by
  intro x
  exact ⟨coefficientSchema, by simp, coefficientInstance x, rfl⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- This projection retains trace/norm values but forgets orbit and fixed-expression
outputs. The bridge below therefore permits only the retained output channels. -/
def invariantRead (a : GaloisRoots.ProblemDefinitions.RootUseAnswer K L) :
    GaloisRoots.InvariantReturn K L := {
  root := a.root
  trace := match a.output with
    | .trace value => value
    | _ => Algebra.trace K L a.root
  norm := match a.output with
    | .norm value => value
    | _ => Algebra.norm K a.root }

def traceNormOutput : GaloisRoots.ProblemDefinitions.InvariantOutput K L → Prop
  | .trace _ => True
  | .norm _ => True
  | .orbit _ => False
  | .fixed _ _ => False

def invariantBridge (p : K[X]) (α : L) :
    RepresentationContext (GaloisRoots.ProblemDefinitions.rootUseProblem (L := L) p) () :=
  { reprofile (GaloisRoots.invariantBridge p α)
      (GaloisRoots.ProblemDefinitions.rootUseProblem p) () invariantRead with
    returns := fun e a => (GaloisRoots.invariantBridge p α).returns e (invariantRead a) ∧
      traceNormOutput a.output }

/-- Target acceptance and a lossless selected channel are required separately. -/
def invariantTargetCertificate (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β)
    (a : GaloisRoots.ProblemDefinitions.RootUseAnswer K L)
    (same : invariantRead a = GaloisRoots.invariantReturn (K := K) α)
    (supported : traceNormOutput a.output)
    (accepted : ProfileAcceptedAnswer (GaloisRoots.ProblemDefinitions.rootUseProblem p) () a) :
    RepresentationProofPackage (invariantBridge p α) α a := by
  let W := reprofileCertificate
    (Q := GaloisRoots.ProblemDefinitions.rootUseProblem (L := L) p) (q := ())
    (GaloisRoots.invariantCertificate p irreducible degree α β rootα rootβ different)
    invariantRead a same
    (GaloisRoots.ProblemDefinitions.root_use_saturated p irreducible degree) accepted
  exact ⟨W.saturation, W.strictness, W.nonDescent,
    ⟨⟨W.auditedDescent.1, supported⟩, W.resolution, W.audit⟩, W.resolution, W.audit⟩

def invariantSchema : Schema where
  Material := K[X] × L
  profile := fun m => GaloisRoots.ProblemDefinitions.rootUseProblem (L := L) m.1
  problem := fun _ => ()
  bridge := fun m => invariantBridge m.1 m.2
  promoted := fun m => m.2
  answer := fun m => GaloisRoots.ProblemDefinitions.traceAnswer (K := K) m.2

def invariantInstance (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α β : L) (rootα : aeval α p = 0) (rootβ : aeval β p = 0) (different : α ≠ β) :
    CertifiedInstance (invariantSchema (K := K) (L := L)) :=
  ⟨(p, α), invariantTargetCertificate p irreducible degree α β rootα rootβ different
    (GaloisRoots.ProblemDefinitions.traceAnswer (K := K) α) rfl True.intro
    (GaloisRoots.ProblemDefinitions.trace_answer_accepted p irreducible degree α rootα)⟩

variable {k : Type w} [Field k] {V : Type z} {E : Type q}

def obstructionBridge (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k) :
    RepresentationContext (GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G) a :=
  reprofile (GraphCohomology.obstructionBridge G a)
    (GraphCohomology.ProblemDefinitions.descentUseProblem G) a id

def obstructionSchema (G : GraphCohomology.Graph V E) : Schema where
  Material := GraphCohomology.Cochain E k × GraphCohomology.Cycle G k
  profile := fun _ => GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G
  problem := fun m => m.1
  bridge := fun m => obstructionBridge G m.1
  promoted := fun m => m.1
  answer := fun m => .inr m.2

def obstructionInstance (G : GraphCohomology.Graph V E) (a : GraphCohomology.Cochain E k)
    (γ : GraphCohomology.Cycle G k) (nonzero : GraphCohomology.period γ a ≠ 0) :
    CertifiedInstance (obstructionSchema (k := k) G) :=
  ⟨(a, γ), reprofileCertificate
    (Q := GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G) (q := a)
    (GraphCohomology.obstructionCertificate G a γ nonzero)
    id (.inr γ) rfl
    ((GraphCohomology.ProblemDefinitions.descent_use_saturated_iff G a).mpr
      ((GraphCohomology.class_nonzero_iff_period G a).mpr ⟨γ, nonzero⟩))
    ((GraphCohomology.ProblemDefinitions.descent_answer_accepted_iff G a (.inr γ)).mpr nonzero)⟩

theorem nonzero_graph_problem_covered (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) (nonzero : GraphCohomology.classOf (k := k) G a ≠ 0) :
    Coverage [obstructionSchema (k := k) G]
      (fun _ : Unit => GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G)
      (fun _ => a) := by
  obtain ⟨γ, periodNonzero⟩ := GraphCohomology.nonzero_class_has_period G a nonzero
  intro _
  exact ⟨obstructionSchema G, by simp, obstructionInstance G a γ periodNonzero, rfl⟩

/-- Matching the profile alone cannot conceal a mismatch of the actual datum. -/
theorem zero_graph_problem_not_instantiated (G : GraphCohomology.Graph V E) :
    ¬ InstantiatedAt (obstructionSchema (k := k) G)
      (GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G)
      (0 : GraphCohomology.Cochain E k) := by
  rintro ⟨C, sameProblem⟩
  have sameDatum : C.material.1 = 0 := by
    exact eq_of_heq (Sigma.mk.inj sameProblem).2
  have sat := C.certificate.saturation
  apply sat (0 : GraphCohomology.Potential V k)
  change GraphCohomology.ProblemDefinitions.potentialDefect G C.material.1 0 = 0
  rw [sameDatum]
  apply (GraphCohomology.ProblemDefinitions.potential_defect_zero_iff G 0 0).mpr
  exact (GraphCohomology.coboundary (k := k) G).map_zero

theorem zero_graph_problem_not_covered (registry : List Schema)
    (G : GraphCohomology.Graph V E) :
    ¬ Coverage registry
      (fun _ : Unit => GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G)
      (fun _ => (0 : GraphCohomology.Cochain E k)) := by
  apply passing_problem_blocks_coverage registry
    (fun _ : Unit => GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G)
    (fun _ => (0 : GraphCohomology.Cochain E k)) () (0 : GraphCohomology.Potential V k)
  apply (GraphCohomology.ProblemDefinitions.potential_defect_zero_iff G 0 0).mpr
  exact (GraphCohomology.coboundary (k := k) G).map_zero

theorem mixed_graph_family_not_covered (G : GraphCohomology.Graph V E)
    (a : GraphCohomology.Cochain E k) :
    ¬ Coverage [obstructionSchema (k := k) G]
      (fun _ : Bool => GraphCohomology.ProblemDefinitions.descentUseProblem (k := k) G)
      (fun flag => if flag then a else (0 : GraphCohomology.Cochain E k)) := by
  intro covered
  obtain ⟨S, listed, realization⟩ := covered false
  have sameSchema : S = obstructionSchema (k := k) G := by simpa using listed
  subst S
  exact zero_graph_problem_not_instantiated G realization

theorem triangle_coverage_control :
    Coverage [obstructionSchema (k := ℚ) GraphCohomology.triangle]
      (fun _ : Unit => GraphCohomology.ProblemDefinitions.descentUseProblem (k := ℚ) GraphCohomology.triangle)
      (fun _ => GraphCohomology.triangleWitness (k := ℚ)) ∧
    ¬ Coverage [obstructionSchema (k := ℚ) GraphCohomology.triangle]
      (fun _ : Bool => GraphCohomology.ProblemDefinitions.descentUseProblem (k := ℚ) GraphCohomology.triangle)
      (fun flag => if flag then GraphCohomology.triangleWitness (k := ℚ)
        else (0 : GraphCohomology.Cochain (Fin 3) ℚ)) :=
  ⟨nonzero_graph_problem_covered _ _ (GraphCohomology.triangle_h1 (k := ℚ)).2,
    mixed_graph_family_not_covered _ _⟩

end SixBirdsSAU.Domain.ProfileTransferCases
