import SixBirdsSAU.Cases.Imaginary

/-!
A concrete exact-update SAU certificate. The candidate class consists of lower
half-steps. A returned answer is a certified root/composite pair on the declared
four-phase extension; it is not a half-step on the three-state lower carrier.
Logical defects are pass propositions, with truth as the threshold.
-/

namespace SixBirdsSAU.Cases.Imaginary

open Framework

structure RootCompositeReturn where
  operation : C4 → C4
  lower : Y3 → Y3

def returnPasses (a : RootCompositeReturn) : Prop :=
  Descends realShadow (fun x => a.operation (a.operation x)) a.lower ∧
    a.lower = lowerReversal

def returnNonclaim (a : RootCompositeReturn) : Prop :=
  ¬ ∃ lower : Y3 → Y3, Descends realShadow a.operation lower

def rootProfile : LowerProblemProfile where
  LowerTheory := Y3
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => Y3 → Y3
  Answer := fun _ => RootCompositeReturn
  Defect := fun _ => Prop
  lowerDefect := fun _ h => SameLayerHalfStep h
  answerDefect := fun _ a => returnPasses a
  lowerEvaluation := fun _ d => d
  visibleOrBridged := fun _ a => a.lower = lowerReversal
  sourcePolicy := fun _ a => a.operation = quarterTurn
  auditPolicy := fun _ a =>
    Descends realShadow (fun x => a.operation (a.operation x)) a.lower
  lowerNonclaims := fun _ a => returnNonclaim a

def rootReturn : RootCompositeReturn := ⟨quarterTurn, lowerReversal⟩

theorem rootProfile_saturated : ProfileSaturated rootProfile () := by
  intro h passes
  exact lem_imag_no_same_layer_root ⟨h, passes⟩

theorem rootReturn_passes : AnswerPasses rootProfile () rootReturn :=
  ⟨lem_imag_G2_descends, rfl⟩

theorem rootReturn_accepted : ProfileAcceptedAnswer rootProfile () rootReturn :=
  ⟨rfl, rootReturn_passes, rfl, lem_imag_G2_descends, lem_imag_G_nondescends⟩

inductive RootClaim where
  | squareIsLower
  | quarterIsLower
  deriving DecidableEq, Repr

def lowerClaim (c : RootClaim) : Prop := c = RootClaim.squareIsLower

inductive RootSource where
  | finitePhaseComputation
  | lowerReversalLaw
  deriving DecidableEq, Repr

def rootBridge : UpdateContext rootProfile () where
  State := C4
  Lower := Y3
  PromotedView := C4
  Claim := RootClaim
  Source := RootSource
  shadow := realShadow
  promotedView := id
  expression := fun U x => U (U x)
  lowerReturn := fun a => a.lower
  available := lowerClaim
  permitted := lowerClaim
  claimed := fun _ _ => lowerClaim
  declaredSources := fun s => s = .finitePhaseComputation ∨ s = .lowerReversalLaw
  usedSources := fun _ _ s => s = .finitePhaseComputation ∨ s = .lowerReversalLaw
  admissible := fun U => U = quarterTurn
  gate := fun U a =>
    if U .one = a.operation .one ∧ U .i = a.operation .i ∧
        U .negOne = a.operation .negOne ∧ U .negI = a.operation .negI ∧
        a.lower .neg = .pos ∧ a.lower .zero = .zero ∧ a.lower .pos = .neg
      then .pass else .fail

theorem rootBridge_strict : Strict rootBridge.shadow rootBridge.promotedView := by
  exact ⟨C4.i, C4.negI, rfl, show C4.i ≠ C4.negI by decide⟩

theorem rootBridge_audits : rootBridge.AuditPasses quarterTurn rootReturn := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [rootBridge, rootReturn, quarterTurn, lowerReversal]
  · intro c hc
    exact hc
  · intro c hc
    exact hc
  · intro c hc
    exact hc

def rootCertificate : ProofPackage rootBridge quarterTurn rootReturn where
  saturation := rootProfile_saturated
  strictness := rootBridge_strict
  nonDescent := lem_imag_G_nondescends
  auditedDescent := ⟨lem_imag_G2_descends, rootReturn_accepted, rootBridge_audits⟩
  resolution := rootReturn_accepted
  audit := rootBridge_audits

theorem rootComposite_sau : SAU rootBridge quarterTurn rootReturn := ⟨rootCertificate⟩

theorem rootComposite_useful : Useful rootBridge :=
  (certificate_soundness rootCertificate).2.2.2.2.2

theorem quarterTurn_not_claimed_lower :
    ¬ rootBridge.claimed quarterTurn rootReturn RootClaim.quarterIsLower := by
  intro h
  cases h

/-- The finite gate compares every phase and every lower state. -/
theorem rootBridge_gate_sound (U : C4 → C4) (a : RootCompositeReturn)
    (hgate : rootBridge.gate U a = PaperGateStatus.pass) :
    U = a.operation ∧ a.lower = lowerReversal := by
  have hmatch : U .one = a.operation .one ∧ U .i = a.operation .i ∧
      U .negOne = a.operation .negOne ∧ U .negI = a.operation .negI ∧
      a.lower .neg = .pos ∧ a.lower .zero = .zero ∧ a.lower .pos = .neg := by
    by_cases h : U .one = a.operation .one ∧ U .i = a.operation .i ∧
        U .negOne = a.operation .negOne ∧ U .negI = a.operation .negI ∧
        a.lower .neg = .pos ∧ a.lower .zero = .zero ∧ a.lower .pos = .neg
    · exact h
    · simp [rootBridge, h] at hgate
  obtain ⟨h1, hi, hn1, hni, hn, hz, hp⟩ := hmatch
  constructor
  · funext x
    cases x <;> assumption
  · funext y
    cases y <;> assumption

theorem identity_gate_fails : rootBridge.gate id rootReturn = PaperGateStatus.fail := by
  simp [rootBridge, rootReturn, quarterTurn]

theorem identity_has_no_certificate : ¬ SAU rootBridge id rootReturn := by
  rintro ⟨w⟩
  apply w.nonDescent
  exact ⟨id, fun _ => rfl⟩

/-- Any recovery of a passing lower half-step would contradict the actual saturation proof. -/
theorem no_half_step_recovery :
    ¬ ∃ recover : RootCompositeReturn → (Y3 → Y3),
      ∀ a, returnPasses a → SameLayerHalfStep (recover a) :=
  no_passing_return_to_candidate rootProfile () rootProfile_saturated rootReturn rootReturn_passes

end SixBirdsSAU.Cases.Imaginary
