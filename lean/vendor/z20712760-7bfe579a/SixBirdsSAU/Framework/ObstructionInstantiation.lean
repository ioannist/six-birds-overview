import SixBirdsSAU.Framework.ProfileInstantiation

/-!
A general declared exactness problem and obstruction-return protocol. The host
supplies actual datum/witness/class maps and its zero-iff-exactness law. Arbitrary
answer types retain their own checked evidence and positive/negative decoding.
The theorem does not assume a nonzero class: saturation derives it for this
same lower problem. Ordinary positive resolution is possible without saturation.
-/

namespace SixBirdsSAU.Framework.ObstructionInstantiation

open scoped Classical

structure Host where
  Witness : Type u
  Datum : Type v
  Ledger : Type w
  Answer : Type x
  realize : Witness → Datum
  classOf : Datum → Ledger
  zero : Ledger
  exactIff : ∀ datum, classOf datum = zero ↔ ∃ witness, realize witness = datum
  decode : Datum → Answer → Witness ⊕ Ledger
  evidence : Datum → Answer → Prop

def Host.passes (H : Host) (datum : H.Datum) (answer : H.Answer) : Prop :=
  H.evidence datum answer ∧ match H.decode datum answer with
    | .inl witness => H.realize witness = datum
    | .inr ledger => ledger = H.classOf datum ∧ ledger ≠ H.zero

def Host.scope (H : Host) (datum : H.Datum) (answer : H.Answer) : Prop :=
  match H.decode datum answer with
  | .inl witness => H.realize witness = datum
  | .inr _ => ¬ ∃ witness, H.realize witness = datum

noncomputable def Host.problem (H : Host) : LowerProblemProfile where
  LowerTheory := H.Witness
  Instrument := Unit
  Problem := H.Datum
  Candidate := fun _ => H.Witness
  Answer := fun _ => H.Answer
  Defect := fun _ => Nat
  lowerDefect := fun datum witness => if H.realize witness = datum then 0 else 1
  answerDefect := fun datum answer => if H.passes datum answer then 0 else 1
  lowerEvaluation := fun _ defect => defect = 0
  visibleOrBridged := H.passes
  sourcePolicy := H.passes
  auditPolicy := H.passes
  lowerNonclaims := H.scope

theorem candidate_passes_iff (H : Host) (datum : H.Datum) (witness : H.Witness) :
    CandidatePasses H.problem datum witness ↔ H.realize witness = datum := by
  classical
  simp [CandidatePasses, EvalTheta0, Host.problem]

theorem passing_implies_scope (H : Host) (datum : H.Datum) (answer : H.Answer)
    (passing : H.passes datum answer) : H.scope datum answer := by
  unfold Host.scope
  cases decoded : H.decode datum answer with
  | inl witness => simpa only [decoded] using passing.2
  | inr ledger =>
    have pair : ledger = H.classOf datum ∧ ledger ≠ H.zero := by
      simpa only [decoded] using passing.2
    intro exactness
    exact pair.2 (pair.1.trans ((H.exactIff datum).mpr exactness))

theorem answer_accepted_iff (H : Host) (datum : H.Datum) (answer : H.Answer) :
    ProfileAcceptedAnswer H.problem datum answer ↔ H.passes datum answer := by
  classical
  constructor
  · intro accepted
    exact accepted.1
  · intro passing
    refine ⟨passing, ?_, passing, passing, passing_implies_scope H datum answer passing⟩
    simp [AnswerPasses, EvalTheta0, Host.problem, passing]

inductive Claim where
  | thisDatumExact | thisDatumNonexact | allDataExact
  deriving DecidableEq

inductive Source where
  | realizationMap | classCriterion | answerEvidence
  deriving DecidableEq

def Host.selectedClaim (H : Host) (datum : H.Datum) (answer : H.Answer) : Claim → Prop :=
  match H.decode datum answer with
  | .inl _ => fun c => c = .thisDatumExact
  | .inr _ => fun c => c = .thisDatumNonexact

noncomputable def Host.bridge (H : Host) (datum : H.Datum) : RepresentationContext H.problem datum where
  State := H.Datum
  Old := Unit
  New := H.Ledger
  Structure := H.Datum
  Expression := H.Ledger
  Claim := Claim
  Source := Source
  oldView := fun _ => ()
  newView := H.classOf
  expression := H.classOf
  lowerRepresentable := fun U => ∃ witness, H.realize witness = U
  returns := fun expression answer => H.evidence datum answer ∧
    match H.decode datum answer with
    | .inl witness => expression = H.zero ∧ H.realize witness = datum
    | .inr ledger => expression = ledger ∧ ledger ≠ H.zero
  available := fun c => match c with
    | .thisDatumExact => ∃ witness, H.realize witness = datum
    | .thisDatumNonexact => ¬ ∃ witness, H.realize witness = datum
    | .allDataExact => False
  permitted := fun c => c ≠ .allDataExact
  claimed := fun _ => H.selectedClaim datum
  declaredSources := fun _ => True
  usedSources := fun _ _ _ => True
  admissible := fun U => U = datum
  gate := fun _ answer => if H.passes datum answer then .pass else .fail

theorem accepted_answer_returns (H : Host) (datum : H.Datum) (answer : H.Answer)
    (accepted : ProfileAcceptedAnswer H.problem datum answer) :
    (H.bridge datum).returns ((H.bridge datum).expression datum) answer := by
  have passing := (answer_accepted_iff H datum answer).mp accepted
  change H.evidence datum answer ∧ _
  refine ⟨passing.1, ?_⟩
  change (match H.decode datum answer with
    | .inl witness => H.classOf datum = H.zero ∧ H.realize witness = datum
    | .inr ledger => H.classOf datum = ledger ∧ ledger ≠ H.zero)
  cases decoded : H.decode datum answer with
  | inl witness =>
    have exactness : H.realize witness = datum := by simpa only [decoded] using passing.2
    exact ⟨(H.exactIff datum).mpr ⟨witness, exactness⟩, exactness⟩
  | inr ledger =>
    have pair : ledger = H.classOf datum ∧ ledger ≠ H.zero := by
      simpa only [decoded] using passing.2
    exact ⟨pair.1.symm, pair.2⟩

theorem saturation_iff_nonzero (H : Host) (datum : H.Datum) :
    ProfileSaturated H.problem datum ↔ H.classOf datum ≠ H.zero := by
  constructor
  · intro saturation zero
    obtain ⟨witness, exactness⟩ := (H.exactIff datum).mp zero
    exact saturation witness ((candidate_passes_iff H datum witness).mpr exactness)
  · intro nonzero witness passing
    exact nonzero ((H.exactIff datum).mpr
      ⟨witness, (candidate_passes_iff H datum witness).mp passing⟩)

/-- All four remaining source fields refer to the same datum and answer. The
criterion and actual answer evidence derive both missing mathematical fields. -/
theorem obstruction_instantiation (H : Host) (datum : H.Datum) (answer : H.Answer)
    (saturation : ProfileSaturated H.problem datum)
    (strictness : Strict (H.bridge datum).oldView (H.bridge datum).newView)
    (resolution : ProfileAcceptedAnswer H.problem datum answer)
    (audit : (H.bridge datum).AuditPasses datum answer) :
    RepresentationSAU (H.bridge datum) datum answer ∧ H.classOf datum ≠ H.zero ∧
    ProfileSyntax.Validated (ProfileSyntax.contextInterpretation (H.bridge datum) datum answer) := by
  have nonzero := (saturation_iff_nonzero H datum).mp saturation
  have hidden : ¬ (H.bridge datum).lowerRepresentable datum :=
    fun exactness => nonzero ((H.exactIff datum).mpr exactness)
  let W : RepresentationProofPackage (H.bridge datum) datum answer :=
    ⟨saturation, strictness, hidden,
      ⟨accepted_answer_returns H datum answer resolution, resolution, audit⟩, resolution, audit⟩
  exact ⟨⟨W⟩, nonzero, ProfileSyntax.certificate_validates_syntax _ _ _ W⟩

theorem positive_answer_not_saturated (H : Host) (datum : H.Datum) (answer : H.Answer)
    (accepted : ProfileAcceptedAnswer H.problem datum answer)
    (positive : ∃ witness, H.decode datum answer = .inl witness) :
    ¬ ProfileSaturated H.problem datum := by
  obtain ⟨witness, decoded⟩ := positive
  have passing := (answer_accepted_iff H datum answer).mp accepted
  have exactness : H.realize witness = datum := by simpa [Host.passes, decoded] using passing.2
  intro saturation
  exact saturation witness ((candidate_passes_iff H datum witness).mpr exactness)

variable {P : LowerProblemProfile} {p : P.Problem}

/-- The general protocol keeps an arbitrary original lower profile and bridge.
The selected class, accepted-answer decoding and audited negative readout are
actual typed maps and laws, rather than an assumed theorem proposition. -/
structure Protocol (B : RepresentationContext P p) (U : B.Structure) where
  Ledger : Type u
  zero : Ledger
  classValue : Ledger
  exactIff : classValue = zero ↔ B.lowerRepresentable U
  candidateSound : B.lowerRepresentable U → ∃ witness : Cand0 P p, CandidatePasses P p witness
  read : B.Expression → Ledger
  selectedRead : read (B.expression U) = classValue
  decode : Ans0 P p → Cand0 P p ⊕ Ledger
  accepted : ∀ answer, ProfileAcceptedAnswer P p answer → match decode answer with
    | .inl witness => CandidatePasses P p witness
    | .inr ledger => ledger = classValue ∧ ledger ≠ zero
  negativeReturn : ∀ answer ledger, ProfileAcceptedAnswer P p answer →
    decode answer = .inr ledger → read (B.expression U) = ledger → ledger ≠ zero →
    B.returns (B.expression U) answer

/-- Saturation derives non-descent and rejects the positive branch. The
declared protocol returns the same accepted negative answer on the same bridge.
No fixed nonzero-class premise or returned-answer type replacement is imposed. -/
theorem protocol_instantiation (B : RepresentationContext P p) (U : B.Structure)
    (C : Protocol B U) (answer : Ans0 P p) (saturation : ProfileSaturated P p)
    (strictness : Strict B.oldView B.newView) (resolution : ProfileAcceptedAnswer P p answer)
    (audit : B.AuditPasses U answer) :
    RepresentationSAU B U answer ∧ C.classValue ≠ C.zero ∧
    ProfileSyntax.Validated (ProfileSyntax.contextInterpretation B U answer) := by
  have hidden : ¬ B.lowerRepresentable U := by
    intro representable
    obtain ⟨witness, passing⟩ := C.candidateSound representable
    exact saturation witness passing
  have nonzero : C.classValue ≠ C.zero := fun zero => hidden (C.exactIff.mp zero)
  have decodedPass := C.accepted answer resolution
  have returned : B.returns (B.expression U) answer := by
    cases decoded : C.decode answer with
    | inl witness =>
      have passing : CandidatePasses P p witness := by simpa only [decoded] using decodedPass
      exact False.elim (saturation witness passing)
    | inr ledger =>
      have pair : ledger = C.classValue ∧ ledger ≠ C.zero := by
        simpa only [decoded] using decodedPass
      exact C.negativeReturn answer ledger resolution decoded
        (C.selectedRead.trans pair.1.symm) pair.2
  let W : RepresentationProofPackage B U answer :=
    ⟨saturation, strictness, hidden, ⟨returned, resolution, audit⟩, resolution, audit⟩
  exact ⟨⟨W⟩, nonzero, ProfileSyntax.certificate_validates_syntax _ _ _ W⟩

noncomputable def Host.protocol (H : Host) (datum : H.Datum) : Protocol (H.bridge datum) datum where
  Ledger := H.Ledger
  zero := H.zero
  classValue := H.classOf datum
  exactIff := H.exactIff datum
  candidateSound := by
    rintro ⟨witness, exactness⟩
    exact ⟨witness, (candidate_passes_iff H datum witness).mpr exactness⟩
  read := id
  selectedRead := rfl
  decode := H.decode datum
  accepted := by
    intro answer accepted
    have passing := (answer_accepted_iff H datum answer).mp accepted
    cases decoded : H.decode datum answer with
    | inl witness =>
      exact (candidate_passes_iff H datum witness).mpr (by simpa only [decoded] using passing.2)
    | inr ledger => simpa only [decoded] using passing.2
  negativeReturn := by
    intro answer ledger accepted decoded equation nonzero
    have passing := (answer_accepted_iff H datum answer).mp accepted
    change H.evidence datum answer ∧ _
    refine ⟨passing.1, ?_⟩
    change (match H.decode datum answer with
      | .inl witness => H.classOf datum = H.zero ∧ H.realize witness = datum
      | .inr value => H.classOf datum = value ∧ value ≠ H.zero)
    simpa only [decoded] using (show H.classOf datum = ledger ∧ ledger ≠ H.zero from
      ⟨equation, nonzero⟩)

end SixBirdsSAU.Framework.ObstructionInstantiation
