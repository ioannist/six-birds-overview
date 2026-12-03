import SixBirdsSAU.Framework.BasicAuditReduction
import SixBirdsSAU.Framework.NativePromotionBridge

/-!
Whole-family replay is stronger than equality of one accepted answer. It gives
literal identity of the original mathematical context and preserves judgments
under the same instrument. Native landings retain the original submitted fields,
I0, IB, package audits and comparison ledger, tied to the replacement's actual
decoded expression. Source-use/syntax identity is a separate obligation. Nothing
here turns the weaker answer-role minimum into a whole-family minimum.
-/
noncomputable section
namespace SixBirdsSAU.Framework.BasicAuditReplay
open BasicAuditGrammar BasicAuditReduction
universe u
variable {P : LowerProblemProfile} {p : P.Problem} {B : RepresentationContext P p}
  {A C E : Type u}

def WholeAt (binding : Binding B A C) (readers : Readers B A) (selected : Term A E) : Prop :=
  ∀ U, readers.read selected (selected.eval (binding.inputRead U)) = B.expression U

theorem whole_iff_context_identity (binding : Binding B A C) (readers : Readers B A)
    (selected : Term A E) :
    WholeAt binding readers selected ↔ replayContext binding readers selected = B := by
  constructor
  · intro whole
    have functions : (fun U => readers.read selected (selected.eval (binding.inputRead U))) =
        B.expression := funext whole
    change { B with expression := _ } = B
    rw [functions]
  · intro identical U
    have functions : (fun input => readers.read selected (selected.eval (binding.inputRead input))) =
        B.expression := by
      cases B
      simpa [replayContext, RepresentationContext.mk.injEq] using identical
    exact congrFun functions U

def wholePolicy (binding : Binding B A C) (readers : Readers B A) : RolePolicy A (Ans0 P p) where
  accepts := fun selected value answer => readers.policy.accepts selected value answer ∧
    WholeAt binding readers selected

theorem root_whole (binding : Binding B A C) (readers : Readers B A)
    (rootLaw : ∀ value, readers.read binding.program value = binding.expressionRead.symm value) :
    WholeAt binding readers binding.program := by
  intro U
  rw [rootLaw, bound_expression_exact binding U]

theorem same_output_whole (binding : Binding B A C) (fallback : B.Expression)
    (selected : Term A C) (family : selected.eval = binding.program.eval) :
    WholeAt binding (exactReaders binding fallback) selected := by
  intro U
  have reader : (exactReaders binding fallback).read selected
      (selected.eval (binding.inputRead U)) = binding.expressionRead.symm (selected.eval (binding.inputRead U)) := by
    simp [exactReaders]
  rw [reader, family]
  exact bound_expression_exact binding U

theorem whole_role_iff (binding : Binding B A C) (readers : Readers B A)
    (selected : Term A E) (input : A) (answer : Ans0 P p) :
    RoleAt (wholePolicy binding readers) selected input answer ↔
      RoleAt readers.policy selected input answer ∧ WholeAt binding readers selected := Iff.rfl

/-- The fixed whole-family role has its own minimum, without silently changing
the original weaker answer/proof-role selection theorem. -/
theorem whole_reduced_exists (binding : Binding B A C) (readers : Readers B A)
    (U : B.Structure) (answer : Ans0 P p) (original : binding.CertifiedAt U answer)
    (rootPermitted : readers.permitted binding.program (readers.read binding.program))
    (rootLaw : ∀ value, readers.read binding.program value = binding.expressionRead.symm value) :
    ∃ (F : Type u) (selected : Term A F), Subterm selected binding.program ∧
      Reduced binding.declaration (wholePolicy binding readers) selected (binding.inputRead U) answer ∧
      replayContext binding readers selected = B ∧
      ∀ label ∈ selected.labels, label ∈ registry := by
  have rootRole : RoleAt readers.policy binding.program (binding.inputRead U) answer := by
    refine ⟨rootPermitted, ?_⟩
    rw [rootLaw, bound_expression_exact binding U]
    obtain ⟨W⟩ := original.2
    exact W.auditedDescent.1
  obtain ⟨F, selected, occurs, reduced, _⟩ :=
    exists_reduced_subterm binding.declaration (wholePolicy binding readers) binding.program
      (binding.inputRead U) answer original.1 ⟨rootRole, root_whole binding readers rootLaw⟩
  exact ⟨F, selected, occurs, reduced,
    (whole_iff_context_identity binding readers selected).mp reduced.2.1.2,
    all_labels_registered selected⟩

theorem original_whole_minimum (binding : Binding B A C) (U : B.Structure)
    (answer : Ans0 P p) (original : binding.CertifiedAt U answer) :
    ∃ (F : Type u) (selected : Term A F), Subterm selected binding.program ∧
      Reduced binding.declaration (wholePolicy binding (exactReaders binding (B.expression U)))
        selected (binding.inputRead U) answer ∧
      replayContext binding (exactReaders binding (B.expression U)) selected = B ∧
      ∀ label ∈ selected.labels, label ∈ registry := by
  exact whole_reduced_exists binding (exactReaders binding (B.expression U)) U answer original
    (exact_readers_permitted binding (B.expression U) binding.program)
    (exact_readers_root_law binding (B.expression U))

/-- This preserves an already defined judgment; it does not create acceptance.
The readout function and every other judgment input are identical on both sides. -/
theorem judgment_replay_iff (binding : Binding B A C) (readers : Readers B A)
    (selected : Term A E) (whole : WholeAt binding readers selected)
    (J : ClaimContext) (theoryRead : RepresentationContext P p → J.Theory)
    (scope : J.Gamma) (instrument : J.Instrument) (claim : J.Claim) (status : PaperClaimStatus) :
    Claims J scope (theoryRead (replayContext binding readers selected)) instrument claim status ↔
      Claims J scope (theoryRead B) instrument claim status := by
  rw [(whole_iff_context_identity binding readers selected).mp whole]

theorem declared_claim_replay_iff (binding : Binding B A C) (readers : Readers B A)
    (selected : Term A E) (whole : WholeAt binding readers selected)
    (U : B.Structure) (answer : Ans0 P p) (scope : DeclaredInstrumentJudgment.Scope B)
    (instrument : DeclaredInstrumentJudgment.InstrumentFor B)
    (claim : InstrumentLicensing.Claim B.Claim) (status : PaperClaimStatus) :
    Claims (DeclaredInstrumentJudgment.context B U answer) scope
      (replayContext binding readers selected) instrument claim status ↔
    Claims (DeclaredInstrumentJudgment.context B U answer) scope B instrument claim status := by
  exact judgment_replay_iff binding readers selected whole
    (DeclaredInstrumentJudgment.context B U answer) id scope instrument claim status

/-- Declaration of the actual projection is separate from every original
certificate field. A projection expression alone supplies none of those fields. -/
theorem projection_requires_original_certificate (binding : Binding B A C) (shadow : A → C)
    (projection : binding.program = .primitive (.projection C shadow))
    (U : B.Structure) (answer : Ans0 P p) :
    binding.CertifiedAt U answer ↔
      binding.declaration.recorded (.primitive (.projection C shadow)) ∧
      ProfileSaturated P p ∧ Strict B.oldView B.newView ∧ ¬ B.lowerRepresentable U ∧
      B.AuditedReturn U answer ∧ ProfileAcceptedAnswer P p answer ∧ B.AuditPasses U answer := by
  change (binding.program.Audits binding.declaration (binding.inputRead U) ∧ RepresentationSAU B U answer) ↔ _
  rw [projection]
  constructor
  · rintro ⟨⟨recorded, _⟩, ⟨W⟩⟩
    exact ⟨recorded, W.saturation, W.strictness, W.nonDescent, W.auditedDescent, W.resolution, W.audit⟩
  · rintro ⟨recorded, saturated, strict, hidden, descent, resolved, audit⟩
    refine ⟨⟨recorded, True.intro⟩, ⟨?packet⟩⟩
    exact { saturation := saturated
            strictness := strict
            nonDescent := hidden
            auditedDescent := descent
            resolution := resolved
            audit := audit }

section Native
open NativePromotionBridge
variable {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
  {descriptor : SignatureSyntax.ErasedProfile} {package : Package F Γ₀ descriptor}

theorem native_decoded_expression (raw : Raw package)
    (binding : Binding package.bridge A C) (readers : Readers package.bridge A)
    (selected : Term A E) (whole : WholeAt binding readers selected) :
    readers.read selected (selected.eval (binding.inputRead raw.promoted)) = raw.typing.decodedExpression :=
  (whole raw.promoted).trans raw.typing.decoded_expression.symm

/-- The actual computed expression is coupled to the original submitted native
record, whose I0, IB, audit ledger and comparison states are kept unchanged. -/
theorem native_whole_landing (raw : Raw package) (declaration : NativePromotionBridge.Declaration package)
    (binding : Binding package.bridge A C) (readers : Readers package.bridge A)
    (selected : Term A E) (whole : WholeAt binding readers selected)
    (checked : selected.Audits binding.declaration (binding.inputRead raw.promoted))
    (validated : raw.Validated declaration) :
    selected.Audits binding.declaration (binding.inputRead raw.promoted) ∧
    readers.read selected (selected.eval (binding.inputRead raw.promoted)) = raw.typing.decodedExpression ∧
    Claims (NativeTheoryJudgment.context raw.instance package.native declaration.states declaration.instrument)
      declaration.scope package.native.transition
      (NativeTheoryJudgment.nativeInstrument package.native declaration.instrument)
      .useful PaperClaimStatus.accepted ∧
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer raw.answer) PaperClaimStatus.accepted ∧
    ∀ candidate : F.data.Candidate F.problem,
      ¬ Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
        (.candidate candidate) PaperClaimStatus.accepted := by
  exact ⟨checked, native_decoded_expression raw binding readers selected whole,
    validated_useful raw declaration validated, validated_lower_answer raw declaration validated,
    all_original_candidates_excluded raw declaration validated⟩

theorem native_whole_minimum (raw : Raw package) (declaration : NativePromotionBridge.Declaration package)
    (binding : Binding package.bridge A C)
    (checked : binding.program.Audits binding.declaration (binding.inputRead raw.promoted))
    (validated : raw.Validated declaration) :
    ∃ (G : Type u) (selected : Term A G), Subterm selected binding.program ∧
      Reduced binding.declaration
        (wholePolicy binding (exactReaders binding (package.bridge.expression raw.promoted)))
        selected (binding.inputRead raw.promoted) raw.answer ∧
      replayContext binding (exactReaders binding (package.bridge.expression raw.promoted)) selected = package.bridge ∧
      (exactReaders binding (package.bridge.expression raw.promoted)).read selected
        (selected.eval (binding.inputRead raw.promoted)) = raw.typing.decodedExpression := by
  have original : binding.CertifiedAt raw.promoted raw.answer :=
    ⟨checked, submitted_validated_implies_certificate _ _ _ raw.submission validated.1⟩
  obtain ⟨G, selected, occurs, reduced, identical, _⟩ := original_whole_minimum binding _ _ original
  exact ⟨G, selected, occurs, reduced, identical,
    native_decoded_expression raw binding _ selected reduced.2.1.2⟩

def NativeReplay (raw : Raw package) (declaration : NativePromotionBridge.Declaration package)
    (binding : Binding package.bridge A C) : Prop :=
  ∃ (G : Type u) (selected : Term A G), Subterm selected binding.program ∧
    Reduced binding.declaration
      (wholePolicy binding (exactReaders binding (package.bridge.expression raw.promoted)))
      selected (binding.inputRead raw.promoted) raw.answer ∧
    replayContext binding (exactReaders binding (package.bridge.expression raw.promoted)) selected = package.bridge ∧
    (exactReaders binding (package.bridge.expression raw.promoted)).read selected
      (selected.eval (binding.inputRead raw.promoted)) = raw.typing.decodedExpression ∧
    Claims (NativeTheoryJudgment.context raw.instance package.native declaration.states declaration.instrument)
      declaration.scope package.native.transition
      (NativeTheoryJudgment.nativeInstrument package.native declaration.instrument)
      .useful PaperClaimStatus.accepted ∧
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer raw.answer) PaperClaimStatus.accepted ∧
    ∀ candidate : F.data.Candidate F.problem,
      ¬ Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
        (.candidate candidate) PaperClaimStatus.accepted

theorem native_selected_replay (raw : Raw package) (declaration : NativePromotionBridge.Declaration package)
    (binding : Binding package.bridge A C) (selected : Term A E)
    (occurs : Subterm selected binding.program)
    (reduced : Reduced binding.declaration
      (wholePolicy binding (exactReaders binding (package.bridge.expression raw.promoted)))
      selected (binding.inputRead raw.promoted) raw.answer)
    (validated : raw.Validated declaration) : NativeReplay raw declaration binding := by
  have whole := reduced.2.1.2
  exact ⟨E, selected, occurs, reduced, (whole_iff_context_identity _ _ _).mp whole,
    native_decoded_expression raw binding _ selected whole,
    validated_useful raw declaration validated, validated_lower_answer raw declaration validated,
    all_original_candidates_excluded raw declaration validated⟩

theorem native_replay_requires_validation (raw : Raw package) (declaration : NativePromotionBridge.Declaration package)
    (binding : Binding package.bridge A C) (replay : NativeReplay raw declaration binding) :
    raw.Validated declaration := by
  obtain ⟨_, _, _, _, _, _, licensed, _⟩ := replay
  exact (useful_iff_validated raw declaration).mp licensed

def emptyRaw (raw : Raw package) : Raw package :=
  { raw with submission := emptySubmission _ _ _ }

theorem empty_submission_blocks_native_replay (raw : Raw package)
    (declaration : NativePromotionBridge.Declaration package) (binding : Binding package.bridge A C) :
    ¬ NativeReplay (emptyRaw raw) declaration binding := by
  intro replay
  have validated := native_replay_requires_validation _ _ _ replay
  have missing := validated.1 .saturation
  change false = true at missing
  cases missing

theorem native_minimal_landing (raw : Raw package) (declaration : NativePromotionBridge.Declaration package)
    (binding : Binding package.bridge A C)
    (checked : binding.program.Audits binding.declaration (binding.inputRead raw.promoted))
    (validated : raw.Validated declaration) : NativeReplay raw declaration binding := by
  obtain ⟨G, selected, occurs, reduced, identical, expression⟩ :=
    native_whole_minimum raw declaration binding checked validated
  exact ⟨G, selected, occurs, reduced, identical, expression,
    validated_useful raw declaration validated, validated_lower_answer raw declaration validated,
    all_original_candidates_excluded raw declaration validated⟩

def installBinding {descriptor : SignatureSyntax.ErasedProfile} (source : AuditedErasure.RawInstance descriptor)
    (realization : NativeTheoryJudgment.InterfaceRealization source.bridge)
    (carrier : source.profile.LowerTheory ≃ realization.transition.lower.Carrier)
    (binding : Binding source.bridge A C) : Binding (numericBridge source realization carrier) A C where
  program := binding.program
  inputRead := binding.inputRead
  expressionRead := binding.expressionRead
  expressionLaw := binding.expressionLaw
  declaration := binding.declaration

end Native
end SixBirdsSAU.Framework.BasicAuditReplay
end
