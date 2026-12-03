import SixBirdsSAU.Framework.NativeTheoryJudgment

/-!
Native lower instruments keep candidate tests and returned answers separately
typed under the same original defect threshold. Their six policies are declared
on actual content; visibility bridges carry original returns and audits.
PolicyRealization checks component-level relationships with the numeric profile,
without an accepted-claim premise. Claim acceptance also checks original truth.
-/
namespace SixBirdsSAU.Framework.LowerInstrumentJudgment
open AuditedErasure NativeTheoryJudgment

inductive Claim (P : LowerProblemProfile) (p : P.Problem) where
  | candidate (s : Cand0 P p)
  | answer (a : Ans0 P p)

structure InstrumentFor {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) where
  vis : Claim P p → Visibility
  theta : Claim P p → Prop
  bridgePolicy : B.Structure → Prop
  sourcePolicy : Claim P p → Prop
  auditPolicy : Claim P p → Prop
  nonclaimRegister : Claim P p → Prop

structure Scope {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) where
  bridges : List B.Structure
  records : B.Structure → Ans0 P p → Prop
  recordsSound : ∀ U a, records U a → B.returns (B.expression U) a ∧ B.AuditPasses U a

variable {P : LowerProblemProfile} {p : P.Problem} (B : RepresentationContext P p)

def VisibilityPasses (Γ : Scope B) (I : InstrumentFor B) (a : Ans0 P p) : Prop :=
  I.vis (.answer a) = .visible ∨ ∃ U ∈ Γ.bridges, I.bridgePolicy U ∧ Γ.records U a

def CandidateChecks (I : InstrumentFor B) (s : Cand0 P p) : Prop :=
  I.vis (.candidate s) = .visible ∧ I.theta (.candidate s) ∧
    I.sourcePolicy (.candidate s) ∧ I.auditPolicy (.candidate s) ∧
    ¬ I.nonclaimRegister (.candidate s)

def AnswerChecks (Γ : Scope B) (I : InstrumentFor B) (U : B.Structure) (a : Ans0 P p) : Prop :=
  VisibilityPasses B Γ I a ∧ I.theta (.answer a) ∧ I.bridgePolicy U ∧
    I.sourcePolicy (.answer a) ∧ I.auditPolicy (.answer a) ∧ ¬ I.nonclaimRegister (.answer a)

/-- Laws for instrument components, not the desired acceptance judgment. -/
structure PolicyRealization (Γ : Scope B) (I : InstrumentFor B) : Prop where
  candidateThreshold : ∀ s, I.theta (.candidate s) ↔ CandidatePasses P p s
  answerThreshold : ∀ a, I.theta (.answer a) ↔ AnswerPasses P p a
  visibility : ∀ a, VisibilityPasses B Γ I a ↔ P.visibleOrBridged p a
  source : ∀ a, I.sourcePolicy (.answer a) ↔ P.sourcePolicy p a
  audit : ∀ a, I.auditPolicy (.answer a) ↔ P.auditPolicy p a
  nonclaims : ∀ a, (¬ I.nonclaimRegister (.answer a)) ↔ P.lowerNonclaims p a

/-- The actual lower carrier is checked independently of policies. -/
structure ProfileRealization (T : TheoryPackage) (Γ : Scope B) (I : InstrumentFor B) where
  lowerCarrier : P.LowerTheory ≃ T.Carrier
  policies : PolicyRealization B Γ I

def nativeInstrument (T : TheoryPackage) (I : InstrumentFor B) : Instrument := by
  let TheoryType : Type _ := TheoryPackage
  have _selected : TheoryType := T
  exact {
    Theory := TheoryType
    Claim := Claim P p
    Bridge := B.Structure
    vis := I.vis
    theta := I.theta
    bridgePolicy := I.bridgePolicy
    sourcePolicy := I.sourcePolicy
    auditPolicy := I.auditPolicy
    nonclaimRegister := I.nonclaimRegister }

def context (T : TheoryPackage) (I : InstrumentFor B) (U : B.Structure) : ClaimContext := by
  let TheoryType : Type _ := TheoryPackage
  have _selected : TheoryType := T
  let InstrumentType : Type _ := Instrument
  have _declared : InstrumentType := nativeInstrument B T I
  exact {
    Gamma := Scope B
    Theory := TheoryType
    Instrument := InstrumentType
    Claim := Claim P p
    accepts Γ theory instrument claim := theory = T ∧ instrument = nativeInstrument B T I ∧
      (match claim with
      | .candidate s => CandidatePasses P p s ∧ CandidateChecks B I s
      | .answer a => ProfileAcceptedAnswer P p a ∧ AnswerChecks B Γ I U a) ∧
      Nonempty (P.LowerTheory ≃ T.Carrier) }

theorem answer_checks_iff (Γ : Scope B) (I : InstrumentFor B)
    (R : PolicyRealization B Γ I) (U : B.Structure) (a : Ans0 P p) :
    AnswerChecks B Γ I U a ↔ ProfileAcceptedAnswer P p a ∧ I.bridgePolicy U := by
  constructor
  · rintro ⟨visible, threshold, bridge, source, audit, nonclaims⟩
    exact ⟨⟨(R.visibility a).mp visible, (R.answerThreshold a).mp threshold,
      (R.source a).mp source, (R.audit a).mp audit, (R.nonclaims a).mp nonclaims⟩, bridge⟩
  · rintro ⟨⟨visible, threshold, source, audit, nonclaims⟩, bridge⟩
    exact ⟨(R.visibility a).mpr visible, (R.answerThreshold a).mpr threshold, bridge,
      (R.source a).mpr source, (R.audit a).mpr audit, (R.nonclaims a).mpr nonclaims⟩

theorem native_answer_iff (T : TheoryPackage) (Γ : Scope B) (I : InstrumentFor B)
    (R : ProfileRealization B T Γ I) (U : B.Structure) (a : Ans0 P p) :
    Claims (context B T I U) Γ T (nativeInstrument B T I) (.answer a)
      PaperClaimStatus.accepted ↔ ProfileAcceptedAnswer P p a ∧ I.bridgePolicy U := by
  constructor
  · intro licensed
    exact (answer_checks_iff B Γ I R.policies U a).mp licensed.1.2.2.1.2
  · rintro ⟨answer, bridge⟩
    exact ⟨⟨rfl, rfl, ⟨answer,
      (answer_checks_iff B Γ I R.policies U a).mpr ⟨answer, bridge⟩⟩, ⟨R.lowerCarrier⟩⟩, rfl⟩

theorem native_threshold_saturation_iff (Γ : Scope B) (I : InstrumentFor B)
    (R : PolicyRealization B Γ I) :
    (∀ s, ¬ I.theta (.candidate s)) ↔ ProfileSaturated P p := by
  constructor
  · intro blocked s passes
    exact blocked s ((R.candidateThreshold s).mpr passes)
  · intro saturated s passes
    exact saturated s ((R.candidateThreshold s).mp passes)

theorem saturation_blocks_native_candidate (T : TheoryPackage) (Γ : Scope B)
    (I : InstrumentFor B) (U : B.Structure) (saturated : ProfileSaturated P p) (s : Cand0 P p) :
    ¬ Claims (context B T I U) Γ T (nativeInstrument B T I) (.candidate s)
      PaperClaimStatus.accepted :=
  fun licensed => saturated s licensed.1.2.2.1.1

theorem false_answer_blocks (T : TheoryPackage) (Γ : Scope B)
    (I : InstrumentFor B) (U : B.Structure) (a : Ans0 P p)
    (failure : ¬ ProfileAcceptedAnswer P p a) :
    ¬ Claims (context B T I U) Γ T (nativeInstrument B T I) (.answer a)
      PaperClaimStatus.accepted :=
  fun licensed => failure licensed.1.2.2.1.1

theorem denied_selected_bridge_blocks (T : TheoryPackage) (Γ : Scope B)
    (I : InstrumentFor B) (U : B.Structure) (a : Ans0 P p)
    (denied : ¬ I.bridgePolicy U) :
    ¬ Claims (context B T I U) Γ T (nativeInstrument B T I) (.answer a)
      PaperClaimStatus.accepted :=
  fun licensed => denied licensed.1.2.2.1.2.2.2.1

def emptyScope : Scope B := ⟨[], fun _ _ => False, fun _ _ falseRecord => False.elim falseRecord⟩

/-- Both branches evaluate the same original declared threshold. -/
def originalDefect : Claim P p → P.Defect p
  | .candidate s => P.lowerDefect p s
  | .answer a => P.answerDefect p a

noncomputable def canonicalInstrument : InstrumentFor B := by
  classical
  exact {
    vis := fun claim => match claim with
      | .candidate _ => .visible
      | .answer a => if P.visibleOrBridged p a then .visible else .outside
    theta := fun claim => EvalTheta0 P p (originalDefect claim)
    bridgePolicy := B.admissible
    sourcePolicy := fun claim => match claim with
      | .candidate _ => True
      | .answer a => P.sourcePolicy p a
    auditPolicy := fun claim => match claim with
      | .candidate _ => True
      | .answer a => P.auditPolicy p a
    nonclaimRegister := fun claim => match claim with
      | .candidate _ => False
      | .answer a => ¬ P.lowerNonclaims p a }

theorem canonical_visibility_iff (a : Ans0 P p) :
    VisibilityPasses B (emptyScope B) (canonicalInstrument B) a ↔ P.visibleOrBridged p a := by
  classical
  simp [VisibilityPasses, emptyScope, canonicalInstrument]

noncomputable def canonicalPolicyRealization : PolicyRealization B (emptyScope B) (canonicalInstrument B) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, canonical_visibility_iff B,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Classical.not_not⟩

theorem canonical_candidate_checks_iff (s : Cand0 P p) :
    CandidateChecks B (canonicalInstrument B) s ↔ CandidatePasses P p s := by
  simp [CandidateChecks, canonicalInstrument, originalDefect, CandidatePasses, EvalTheta0]

theorem canonical_candidate_iff (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) (U : B.Structure) (s : Cand0 P p) :
    Claims (context B T (canonicalInstrument B) U) (emptyScope B) T
      (nativeInstrument B T (canonicalInstrument B)) (.candidate s) PaperClaimStatus.accepted ↔
      CandidatePasses P p s := by
  constructor
  · intro licensed
    exact licensed.1.2.2.1.1
  · intro passes
    exact ⟨⟨rfl, rfl, ⟨passes, (canonical_candidate_checks_iff B s).mpr passes⟩, ⟨carrier⟩⟩, rfl⟩

theorem canonical_answer_iff (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier) (U : B.Structure) (a : Ans0 P p) :
    Claims (context B T (canonicalInstrument B) U) (emptyScope B) T
      (nativeInstrument B T (canonicalInstrument B)) (.answer a) PaperClaimStatus.accepted ↔
      ProfileAcceptedAnswer P p a ∧ B.admissible U :=
  native_answer_iff B T _ _ ⟨carrier, canonicalPolicyRealization B⟩ U a

variable {E : SignatureSyntax.ErasedProfile}

theorem validated_native_lower (C : RawInstance E) (checked : C.Validated)
    (T : TheoryPackage) (Γ : Scope C.bridge) (I : InstrumentFor C.bridge)
    (R : ProfileRealization C.bridge T Γ I) (permitted : I.bridgePolicy C.promoted) :
    Claims (context C.bridge T I C.promoted) Γ T (nativeInstrument C.bridge T I)
      (.answer C.answer) PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked
  exact (native_answer_iff _ _ _ _ R _ _).mpr ⟨W.resolution, permitted⟩

theorem canonical_validated_native_lower (C : RawInstance E) (checked : C.Validated)
    (T : TheoryPackage) (carrier : C.profile.LowerTheory ≃ T.Carrier) :
    Claims (context C.bridge T (canonicalInstrument C.bridge) C.promoted)
      (emptyScope C.bridge) T (nativeInstrument C.bridge T (canonicalInstrument C.bridge))
      (.answer C.answer) PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked
  exact (canonical_answer_iff _ _ carrier _ _).mpr ⟨W.resolution, W.audit.1⟩


/-- Metadata cannot assign this source profile to an incompatible carrier. -/
theorem incompatible_carrier_blocks (T : TheoryPackage) (Γ : Scope B)
    (I : InstrumentFor B) (U : B.Structure) (claim : Claim P p)
    (incompatible : ¬ Nonempty (P.LowerTheory ≃ T.Carrier)) :
    ¬ Claims (context B T I U) Γ T (nativeInstrument B T I) claim PaperClaimStatus.accepted :=
  fun licensed => incompatible licensed.1.2.2.2

theorem native_instrument_policies (T : TheoryPackage) (I : InstrumentFor B) :
    (nativeInstrument B T I).vis = I.vis ∧ (nativeInstrument B T I).theta = I.theta ∧
    (nativeInstrument B T I).bridgePolicy = I.bridgePolicy ∧
    (nativeInstrument B T I).sourcePolicy = I.sourcePolicy ∧
    (nativeInstrument B T I).auditPolicy = I.auditPolicy ∧
    (nativeInstrument B T I).nonclaimRegister = I.nonclaimRegister :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A visibility record contains this original constructor's actual return and audit. -/
def returnScope (U : B.Structure) (a : Ans0 P p) : Scope B where
  bridges := [U]
  records V answer := V = U ∧ answer = a ∧ B.returns (B.expression V) answer ∧ B.AuditPasses V answer
  recordsSound := fun _ _ record => record.2.2

noncomputable def suppressedInstrument (a : Ans0 P p) : InstrumentFor B := by
  classical
  exact { canonicalInstrument B with
    vis := fun claim => match claim with
      | .candidate _ => .visible
      | .answer b => if b = a then .suppressed else (canonicalInstrument B).vis (.answer b) }

theorem suppressed_visibility_iff (U : B.Structure) (a : Ans0 P p)
    (W : RepresentationProofPackage B U a) (b : Ans0 P p) :
    VisibilityPasses B (returnScope B U a) (suppressedInstrument B a) b ↔ P.visibleOrBridged p b := by
  classical
  by_cases same : b = a
  · subst b
    constructor
    · intro _
      exact W.resolution.1
    · intro _
      exact Or.inr ⟨U, by simp [returnScope], W.audit.1, rfl, rfl, W.auditedDescent.1, W.audit⟩
  · constructor
    · rintro (visible | ⟨V, _, _, record⟩)
      · by_contra absent
        simp [suppressedInstrument, canonicalInstrument, same, absent] at visible
      · exact False.elim (same record.2.1)
    · intro visible
      exact Or.inl (by simp [suppressedInstrument, canonicalInstrument, same, visible])

noncomputable def suppressedPolicyRealization (U : B.Structure) (a : Ans0 P p)
    (W : RepresentationProofPackage B U a) :
    PolicyRealization B (returnScope B U a) (suppressedInstrument B a) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, suppressed_visibility_iff B U a W,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Classical.not_not⟩

theorem suppressed_native_lower (T : TheoryPackage) (carrier : P.LowerTheory ≃ T.Carrier)
    (U : B.Structure) (a : Ans0 P p) (W : RepresentationProofPackage B U a) :
    Claims (context B T (suppressedInstrument B a) U) (returnScope B U a) T
      (nativeInstrument B T (suppressedInstrument B a)) (.answer a) PaperClaimStatus.accepted :=
  (native_answer_iff B T _ _ ⟨carrier, suppressedPolicyRealization B U a W⟩ U a).mpr
    ⟨W.resolution, W.audit.1⟩

theorem suppressed_without_return_record_blocks (T : TheoryPackage) (U : B.Structure) (a : Ans0 P p) :
    ¬ Claims (context B T (suppressedInstrument B a) U) (emptyScope B) T
      (nativeInstrument B T (suppressedInstrument B a)) (.answer a) PaperClaimStatus.accepted := by
  classical
  intro licensed
  have visible := licensed.1.2.2.1.2.1
  simp [VisibilityPasses, emptyScope, suppressedInstrument] at visible

/-- Both native judgments use the same original target and the same lower package. -/
theorem validated_both_contexts (C : RawInstance E) (checked : C.Validated)
    (R : InterfaceRealization C.bridge) (states : List C.bridge.State)
    (Γ₀ : Scope C.bridge) (I₀ : InstrumentFor C.bridge)
    (L : ProfileRealization C.bridge R.transition.lower Γ₀ I₀)
    (lowerBridge : I₀.bridgePolicy C.promoted)
    (ΓB : DeclaredInstrumentJudgment.Scope C.bridge)
    (IB : DeclaredInstrumentJudgment.InstrumentFor C.bridge)
    (bridgePolicies : NativeTheoryJudgment.instrumentReady C ΓB IB)
    (packages : R.packageAudits states) (comparisons : comparisonsDeclared C states) :
    Claims (NativeTheoryJudgment.context C R states IB) ΓB R.transition
      (NativeTheoryJudgment.nativeInstrument R IB) .useful PaperClaimStatus.accepted ∧
    Claims (context C.bridge R.transition.lower I₀ C.promoted) Γ₀ R.transition.lower
      (nativeInstrument C.bridge R.transition.lower I₀) (.answer C.answer) PaperClaimStatus.accepted ∧
    (∀ s : Cand0 C.profile C.problem,
      ¬ Claims (context C.bridge R.transition.lower I₀ C.promoted) Γ₀ R.transition.lower
        (nativeInstrument C.bridge R.transition.lower I₀) (.candidate s) PaperClaimStatus.accepted) := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked
  exact ⟨(NativeTheoryJudgment.native_useful_iff _ _ _ _ _).mpr
      ⟨checked, bridgePolicies, packages, comparisons⟩,
    validated_native_lower C checked _ _ _ L lowerBridge,
    saturation_blocks_native_candidate C.bridge _ _ _ _ W.saturation⟩

end SixBirdsSAU.Framework.LowerInstrumentJudgment
