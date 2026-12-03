import SixBirdsSAU.Framework.TraceBoundary
import SixBirdsSAU.Domain.ExactSixUpgradeCases

noncomputable section
namespace SixBirdsSAU.Domain.TraceBoundaryCases
open Framework Framework.TraceBoundary Framework.TraceCut Framework.NativePromotionBridge
open Framework.DeclaredInstrumentJudgment ExactSixUpgradeCases

abbrev lowerProfile := numericLower NativeTheoryCases.originalInstance
  NativeTheoryCases.imaginaryRealization (Equiv.refl _)
abbrev lowerScope := NativeLowerProfile.emptyScope lowerProfile
abbrev nativePackage := numericPackage NativeTheoryCases.originalInstance
  NativeTheoryCases.imaginaryRealization (Equiv.refl _)
abbrev originalIB := NativeTheoryJudgment.nativeInstrument nativePackage.native originalDeclaration.instrument

def originalStep : Step 2 originalIB := ⟨0, 1, originalRaw.promoted, .field .descent⟩

def traceData : Data 2 lowerProfile originalIB where
  edge a b := a = 0 ∧ b = 1
  earlier := by rintro a b ⟨rfl, rfl⟩; decide
  Object := Fin.cases nativePackage.bridge.Structure (fun _ => lowerProfile.data.Answer lowerProfile.problem)
  object := Fin.cases originalRaw.promoted (fun _ => originalRaw.answer)
  Rule _ := Option originalIB.Bridge
  rule node := if node = 1 then some originalRaw.promoted else none
  bridgeCode _ code := code
  ownRead := Fin.cases (fun _ => .field .nonDescent) (fun _ _ => .field .descent)
  lowerRead := Fin.cases (fun _ => none) (fun _ answer => some (lowerProfile.query (.answer answer)))
  promoted := Fin.cases true (fun _ => false)
  steps := [originalStep]
  auditRecords := [.field .audit]
  nonclaimRecords := []
  final := 1

def traceScope : Scope traceData lowerScope where
  ruleLegal _ code _ := ∀ bridge, code = some bridge → originalIB.bridgePolicy bridge
  discharge step sourceObject targetObject :=
    ∃ (sourceIndex : step.source = 0) (targetIndex : step.target = 1),
      step.bridge = (cast (congrArg traceData.Object sourceIndex) sourceObject) ∧
      nativePackage.bridge.returns (nativePackage.bridge.expression (cast (congrArg traceData.Object sourceIndex) sourceObject))
        (cast (congrArg traceData.Object targetIndex) targetObject) ∧
      nativePackage.bridge.AuditPasses (cast (congrArg traceData.Object sourceIndex) sourceObject) (cast (congrArg traceData.Object targetIndex) targetObject)
  lowerVisibility := ⟨[], [], fun _ _ => False⟩
  sameBridges := rfl
  sameAnswerRecords := by intro b; exact Empty.elim b

theorem original_lower_checks :
    LowerChecks traceData traceScope (lowerProfile.query (.answer originalRaw.answer)) := by
  have accepted := (NativeLowerProfile.native_answer_iff lowerProfile lowerScope originalRaw.answer).mp
    (validated_lower_answer originalRaw originalDeclaration NativePromotionCases.imaginary_validated)
  rcases accepted.2.1 with ⟨visible, threshold, source, audit, nonclaim⟩
  rcases visible with visible | ⟨b, member, _⟩
  · exact ⟨Or.inl visible, threshold, source, audit, nonclaim⟩
  · cases b

theorem original_step_checks : StepChecks traceData traceScope originalStep := by
  have checked := (NativePromotionCases.imaginary_validated.2.1.1 .descent).2
  obtain ⟨ordinary⟩ := submitted_validated_implies_certificate _ _ _ originalRaw.submission
    NativePromotionCases.imaginary_validated.1
  refine ⟨⟨rfl, rfl⟩, by simp [traceData, originalStep], rfl, ?_, checked.2.2.1,
    checked.2.1, checked.2.2.2.2.1, checked.2.2.2.1, checked.2.2.2.2.2,
    lowerProfile.query (.answer originalRaw.answer), rfl, original_lower_checks⟩
  exact ⟨rfl, rfl, rfl, ordinary.auditedDescent.1, ordinary.audit⟩

theorem original_typed : Typed traceData traceScope := by
  constructor
  · intro node bridge code
    fin_cases node
    · simp [traceData] at code
    · have same : originalRaw.promoted = bridge := by simpa [traceData] using code
      rw [← same]
      exact original_step_checks.2.2.2.2.1
  · rintro parent node ⟨rfl, rfl⟩ _ _
    exact ⟨originalStep, by simp [traceData], rfl, rfl, original_step_checks⟩

theorem original_final_visible : LowerVisible traceData traceScope traceData.final := Or.inl rfl

theorem original_hidden : Hidden traceData traceScope 0 := by
  refine ⟨rfl, ?_⟩
  rintro (lower | ⟨step, member, target, _⟩)
  · norm_num [traceData] at lower
  · have same : step = originalStep := by simpa [traceData] using member
    subst step
    norm_num [originalStep] at target

theorem original_hidden_ancestor :
    ∃ hidden, Hidden traceData traceScope hidden ∧ Reach (graph traceData traceScope) hidden traceData.final :=
  ⟨0, original_hidden, .step (b := 1) ⟨rfl, rfl⟩ (.refl _)⟩

theorem original_boundary : ∃ node, Boundary traceData traceScope node :=
  boundary_existence traceData traceScope original_typed original_final_visible original_hidden_ancestor

def missingStepData : Data 2 lowerProfile originalIB := { traceData with steps := [] }

def missingStepScope : Scope missingStepData lowerScope where
  ruleLegal := traceScope.ruleLegal
  discharge := traceScope.discharge
  lowerVisibility := traceScope.lowerVisibility
  sameBridges := traceScope.sameBridges
  sameAnswerRecords := traceScope.sameAnswerRecords

theorem missing_step_keeps_original_answer :
    missingStepData.object 1 = traceData.object 1 ∧
    originalRaw.Validated originalDeclaration := ⟨rfl, NativePromotionCases.imaginary_validated⟩

theorem missing_step_is_not_typed : ¬ Typed missingStepData missingStepScope := by
  intro typed
  have hidden : Hidden missingStepData missingStepScope 0 := by
    refine ⟨rfl, ?_⟩
    simp [LowerVisible, missingStepData, traceData]
  have visible : LowerVisible missingStepData missingStepScope 1 := Or.inl rfl
  obtain ⟨step, member, _⟩ := typed.2 0 1 ⟨rfl, rfl⟩ hidden visible
  simp [missingStepData] at member

/-- The original half-step identity candidate is a different query from the
returned reversal answer. Changing its claim does not change the trace value. -/
def identityCandidate : lowerProfile.data.Candidate lowerProfile.problem := id

def falseLowerData : Data 2 lowerProfile originalIB :=
  { traceData with lowerRead := (Fin.cases (fun _ => none)
      (fun _ _ => some (lowerProfile.query (.candidate identityCandidate)))) }

def falseLowerScope : Scope falseLowerData lowerScope where
  ruleLegal := traceScope.ruleLegal
  discharge := traceScope.discharge
  lowerVisibility := traceScope.lowerVisibility
  sameBridges := traceScope.sameBridges
  sameAnswerRecords := traceScope.sameAnswerRecords

theorem false_lower_query_rejected :
    ¬ LowerChecks falseLowerData falseLowerScope (lowerProfile.query (.candidate identityCandidate)) := by
  intro checked
  have saturated := (validated_soundness originalRaw originalDeclaration
    NativePromotionCases.imaginary_validated).1
  exact saturated identityCandidate ((nativePackage.coherent.threshold _).mp checked.2.1)

theorem false_lower_step_rejected : ¬ StepChecks falseLowerData falseLowerScope originalStep := by
  intro checked
  obtain ⟨lower, actual, passes⟩ := checked.2.2.2.2.2.2.2.2.2
  have same : lowerProfile.query (.candidate identityCandidate) = lower := Option.some.inj actual
  rw [← same] at passes
  exact false_lower_query_rejected passes

theorem false_lower_claim_is_not_typed : ¬ Typed falseLowerData falseLowerScope := by
  intro typed
  have hidden : Hidden falseLowerData falseLowerScope 0 := by
    refine ⟨rfl, ?_⟩
    rintro (lower | ⟨step, member, target, _⟩)
    · norm_num [falseLowerData, traceData] at lower
    · have same : step = originalStep := by simpa [falseLowerData, traceData] using member
      subst step
      norm_num [originalStep] at target
  obtain ⟨step, member, _, _, checked⟩ := typed.2 0 1 ⟨rfl, rfl⟩ hidden (Or.inl rfl)
  have same : step = originalStep := by simpa [falseLowerData, traceData] using member
  subst step
  exact false_lower_step_rejected checked

theorem false_lower_claim_keeps_value_and_native_validation :
    falseLowerData.object 1 = traceData.object 1 ∧
      originalRaw.Validated originalDeclaration := ⟨rfl, NativePromotionCases.imaginary_validated⟩

def doubledSource : nativePackage.bridge.Structure :=
  ImaginaryDefinitions.quarterTurn ∘ ImaginaryDefinitions.quarterTurn

theorem original_source_is_not_doubled : originalRaw.promoted ≠ doubledSource := by
  intro same
  have point := congrFun same (ImaginaryDefinitions.phaseEquiv Cases.Imaginary.C4.one)
  change ImaginaryDefinitions.quarterTurn (ImaginaryDefinitions.phaseEquiv Cases.Imaginary.C4.one) =
    ImaginaryDefinitions.quarterTurn (ImaginaryDefinitions.quarterTurn
      (ImaginaryDefinitions.phaseEquiv Cases.Imaginary.C4.one)) at point
  simp only [ImaginaryDefinitions.quarterTurn_conjugacy] at point
  exact (by decide : Cases.Imaginary.C4.i ≠ Cases.Imaginary.C4.negOne)
    (ImaginaryDefinitions.phaseEquiv.injective point)

def changedSourceData : Data 2 lowerProfile originalIB :=
  { traceData with object := Fin.cases doubledSource (fun _ => originalRaw.answer) }

def changedSourceScope : Scope changedSourceData lowerScope where
  ruleLegal := traceScope.ruleLegal
  discharge := traceScope.discharge
  lowerVisibility := traceScope.lowerVisibility
  sameBridges := traceScope.sameBridges
  sameAnswerRecords := traceScope.sameAnswerRecords

theorem changed_source_step_rejected : ¬ StepChecks changedSourceData changedSourceScope originalStep := by
  intro checked
  obtain ⟨sourceIndex, targetIndex, same, _⟩ := checked.2.2.2.1
  apply original_source_is_not_doubled
  exact same

theorem changed_source_keeps_returned_value :
    changedSourceData.object 1 = traceData.object 1 ∧
      originalRaw.Validated originalDeclaration := ⟨rfl, NativePromotionCases.imaginary_validated⟩

end SixBirdsSAU.Domain.TraceBoundaryCases
end
