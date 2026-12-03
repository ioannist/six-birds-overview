import SixBirdsSAU.Framework.TypedProfile
import SixBirdsSAU.Cases.ImaginaryCertificate
import SixBirdsSAU.Cases.MinimalityControls
import Mathlib.Data.Fintype.Card

/-!
An explicit counterexample to recovery of object identity from a typed profile.
C4 and C8 independently validate the same root/composite recipe. Both answers
contain a promoted operation and its descended square; neither answer is just
the already known lower reversal. Carrier erasure retains that entire recipe.
-/

namespace SixBirdsSAU.Domain.ProfileErasure

open Framework Cases Cases.Imaginary Cases.MinimalityControls
open Framework.TypedProfile

structure RootMaterial where
  State : Type
  shadow : State → Y3
  operation : State → State

structure RootReturn (m : RootMaterial) where
  operation : m.State → m.State
  lower : Y3 → Y3

def rootProfile (m : RootMaterial) : LowerProblemProfile where
  LowerTheory := Y3
  Instrument := Unit
  Problem := Unit
  Candidate := fun _ => Y3 → Y3
  Answer := fun _ => RootReturn m
  Defect := fun _ => Prop
  lowerDefect := fun _ h => SameLayerHalfStep h
  answerDefect := fun _ a =>
    Descends m.shadow (fun x => a.operation (a.operation x)) a.lower ∧
      a.lower = lowerReversal
  lowerEvaluation := fun _ d => d
  visibleOrBridged := fun _ a => a.lower = lowerReversal
  sourcePolicy := fun _ a => a.operation = m.operation
  auditPolicy := fun _ a =>
    Descends m.shadow (fun x => a.operation (a.operation x)) a.lower
  lowerNonclaims := fun _ a => ¬ ∃ lower, Descends m.shadow a.operation lower

def rootReturn (m : RootMaterial) : RootReturn m := ⟨m.operation, lowerReversal⟩

/-- The logical gate compares whole functions; no general decision algorithm is claimed. -/
noncomputable def rootBridge (m : RootMaterial) : UpdateContext (rootProfile m) () := by
  classical
  exact {
    State := m.State
    Lower := Y3
    PromotedView := m.State
    Claim := RootClaim
    Source := RootSource
    shadow := m.shadow
    promotedView := id
    expression := fun U x => U (U x)
    lowerReturn := fun a => a.lower
    available := lowerClaim
    permitted := lowerClaim
    claimed := fun _ _ => lowerClaim
    declaredSources := fun s => s = .finitePhaseComputation ∨ s = .lowerReversalLaw
    usedSources := fun _ _ s => s = .finitePhaseComputation ∨ s = .lowerReversalLaw
    admissible := fun U => U = m.operation
    gate := fun U a => if U = a.operation ∧ a.lower = lowerReversal then .pass else .fail }

noncomputable def rootSkeleton : Skeleton where
  Material := RootMaterial
  profile := rootProfile
  problem := fun _ => ()
  bridge := rootBridge
  update := fun m => m.operation
  answer := rootReturn

theorem rootBridge_gate_iff (m : RootMaterial) (U : m.State → m.State)
    (a : RootReturn m) :
    (rootBridge m).gate U a = PaperGateStatus.pass ↔
      U = a.operation ∧ a.lower = lowerReversal := by
  classical
  simp [rootBridge]

theorem rootBridge_blocks_lower_root (m : RootMaterial) (U : m.State → m.State)
    (a : RootReturn m) :
    ¬ (rootBridge m).claimed U a RootClaim.quarterIsLower := by
  intro h
  cases h

/-- The shared recipe is populated only after the actual domain facts are proved. -/
theorem certify (m : RootMaterial)
    (split : ∃ x y, m.shadow x = m.shadow y ∧ x ≠ y)
    (nonDesc : ¬ ∃ lower, Descends m.shadow m.operation lower)
    (square : Descends m.shadow (fun x => m.operation (m.operation x)) lowerReversal) :
    ProofPackage (rootBridge m) m.operation (rootReturn m) := by
  have sat : ProfileSaturated (rootProfile m) () := by
    intro h passes
    exact lem_imag_no_same_layer_root ⟨h, passes⟩
  have strict : Strict (rootBridge m).shadow (rootBridge m).promotedView := by
    obtain ⟨x, y, hxy, hne⟩ := split
    exact ⟨x, y, hxy, hne⟩
  have accepted : ProfileAcceptedAnswer (rootProfile m) () (rootReturn m) :=
    ⟨rfl, ⟨square, rfl⟩, rfl, square, nonDesc⟩
  have audit : (rootBridge m).AuditPasses m.operation (rootReturn m) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp [rootBridge, rootReturn]
    · intro c hc
      exact hc
    · intro s hs
      exact hs
    · intro c hc
      exact hc
  exact ⟨sat, strict, nonDesc, ⟨square, accepted, audit⟩, accepted, audit⟩

def fourMaterial : RootMaterial := ⟨C4, realShadow, quarterTurn⟩
def eightMaterial : RootMaterial := ⟨Fin 8, shadow8, advance8⟩

theorem four_certificate :
    ProofPackage (rootBridge fourMaterial) quarterTurn (rootReturn fourMaterial) :=
  certify fourMaterial prop_imag_strictness_witness
    lem_imag_G_nondescends lem_imag_G2_descends

theorem eight_certificate :
    ProofPackage (rootBridge eightMaterial) advance8 (rootReturn eightMaterial) :=
  certify eightMaterial
    ⟨(1 : Fin 8), (3 : Fin 8), rfl, show (1 : Fin 8) ≠ 3 by decide⟩
    advance8_nondescends advance8_square_descends

/-- A lower identity update cannot pass by borrowing the eight-state certificate. -/
theorem eight_identity_has_no_certificate :
    ¬ SAU (rootBridge eightMaterial) id (rootReturn eightMaterial) := by
  rintro ⟨W⟩
  apply W.nonDescent
  exact ⟨id, fun _ => rfl⟩

noncomputable def fourInstance : ValidatedInstance rootSkeleton :=
  ⟨fourMaterial, four_certificate⟩
noncomputable def eightInstance : ValidatedInstance rootSkeleton :=
  ⟨eightMaterial, eight_certificate⟩

def fourEnumeration : C4 ≃ Fin 4 :=
  ⟨phaseIndex, phaseAt, phaseAt_phaseIndex, phaseIndex_phaseAt⟩

theorem four_eight_not_isomorphic : ¬ Nonempty (C4 ≃ Fin 8) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr (fourEnumeration.symm.trans e)
  simp at h

/-- Same dependent template, independently validated, with nonisomorphic promoted carriers
and neither promoted update representable in the declared lower layer. -/
theorem profile_not_object_identity :
    ∃ C D : ValidatedInstance rootSkeleton,
      SameTemplate C.raw D.raw ∧
      SAU (rootSkeleton.bridge C.material) (rootSkeleton.update C.material)
        (rootSkeleton.answer C.material) ∧
      SAU (rootSkeleton.bridge D.material) (rootSkeleton.update D.material)
        (rootSkeleton.answer D.material) ∧
      ¬ Nonempty ((rootSkeleton.bridge C.material).State ≃
        (rootSkeleton.bridge D.material).State) ∧
      rootSkeleton.NonDescent C.material ∧ rootSkeleton.NonDescent D.material := by
  exact ⟨fourInstance, eightInstance, rfl, ⟨four_certificate⟩,
    ⟨eight_certificate⟩, four_eight_not_isomorphic,
    lem_imag_G_nondescends, advance8_nondescends⟩

end SixBirdsSAU.Domain.ProfileErasure
