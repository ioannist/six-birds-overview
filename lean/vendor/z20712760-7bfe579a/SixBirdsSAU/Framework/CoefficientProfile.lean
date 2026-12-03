import SixBirdsSAU.Framework.NativePromotionBridge
import Mathlib.Algebra.GroupWithZero.Basic

/-!
The nilpotent fragment of coefficient/standard-part extraction retains the
original direction, whole expression/query family, answer and all policies.
Actual maps and whole return/representability laws declare the interpretation;
no selected usefulness conclusion is stored. General infinitesimal models and
source-wide recognition need their own applicability construction.
-/
namespace SixBirdsSAU.Framework.CoefficientProfile
universe iOriginal

section Profiles
variable {P : LowerProblemProfile} {p : P.Problem}
  {A : Type u} {Q : Type v} {R : Type w}

structure ExtractionData (B : RepresentationContext P p)
    (A : Type u) (Q : Type v) (R : Type w) where
  structureRead : B.Structure ≃ A
  lowerEmbed : P.LowerTheory → A
  lowerLaw : ∀ U, B.lowerRepresentable U ↔ structureRead U ∈ Set.range lowerEmbed
  formed : A → Q → A
  audit : A → R
  expressionRead : B.Expression ≃ (Q → R)
  answerRead : Ans0 P p → Q → R
  returnsLaw : ∀ expression answer,
    B.returns expression answer ↔ expressionRead expression = answerRead answer

/-- The original expression must be the declared extraction on every query. -/
def Extracts {B : RepresentationContext P p} (D : ExtractionData B A Q R)
    (U : B.Structure) : Prop :=
  D.expressionRead (B.expression U) = fun q => D.audit (D.formed (D.structureRead U) q)

def NilpotentAt [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p) (n : ℕ) : Prop :=
  2 ≤ n ∧ D.structureRead U ^ n = 0 ∧ ¬ B.lowerRepresentable U ∧
    Extracts D U ∧ B.AuditedReturn U answer

def HasNilpotentProfile [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p) : Prop :=
  ∃ n, NilpotentAt D U answer n

theorem every_query_return [MonoidWithZero A] {B : RepresentationContext P p}
    {D : ExtractionData B A Q R} {U : B.Structure} {answer : Ans0 P p} {n : ℕ}
    (h : NilpotentAt D U answer n) (q : Q) :
    D.audit (D.formed (D.structureRead U) q) = D.answerRead answer q := by
  have whole := h.2.2.2.1.symm.trans ((D.returnsLaw _ _).mp h.2.2.2.2.1)
  exact congrFun whole q

/-- Uniqueness concerns the whole returned query function. Extra metadata in an
original answer is not silently discarded to assert uniqueness of that answer. -/
theorem whole_readout_unique [MonoidWithZero A] {B : RepresentationContext P p}
    {D : ExtractionData B A Q R} {U : B.Structure} {answer : Ans0 P p} {n : ℕ}
    (h : NilpotentAt D U answer n) :
    ∃! readout : Q → R, ∀ q, readout q = D.audit (D.formed (D.structureRead U) q) := by
  refine ⟨D.answerRead answer, fun q => (every_query_return h q).symm, ?_⟩
  intro other equation
  funext q
  exact (equation q).trans (every_query_return h q)

theorem returned_answer_reads [MonoidWithZero A] {B : RepresentationContext P p}
    {D : ExtractionData B A Q R} {U : B.Structure} {answer : Ans0 P p} {n : ℕ}
    (h : NilpotentAt D U answer n) :
    D.expressionRead (B.expression U) = D.answerRead answer :=
  (D.returnsLaw _ _).mp h.2.2.2.2.1

theorem lower_direction_blocks [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p)
    (base : D.structureRead U ∈ Set.range D.lowerEmbed) :
    ¬ HasNilpotentProfile D U answer := by
  rintro ⟨n, h⟩
  exact h.2.2.1 ((D.lowerLaw U).mpr base)

theorem zero_direction_blocks [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p)
    (zeroDirection : D.structureRead U = 0) (baseZero : 0 ∈ Set.range D.lowerEmbed) :
    ¬ HasNilpotentProfile D U answer :=
  lower_direction_blocks D U answer (by rw [zeroDirection]; exact baseZero)

theorem wrong_extraction_blocks [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p) (q : Q)
    (different : D.expressionRead (B.expression U) q ≠
      D.audit (D.formed (D.structureRead U) q)) : ¬ HasNilpotentProfile D U answer := by
  rintro ⟨n, h⟩
  exact different (congrFun h.2.2.2.1 q)

theorem wrong_answer_blocks [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p) (q : Q)
    (different : D.audit (D.formed (D.structureRead U) q) ≠ D.answerRead answer q) :
    ¬ HasNilpotentProfile D U answer := by
  rintro ⟨n, h⟩
  exact different (every_query_return h q)

theorem failed_audit_blocks [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) (U : B.Structure) (answer : Ans0 P p)
    (failed : ¬ B.AuditPasses U answer) : ¬ HasNilpotentProfile D U answer := by
  rintro ⟨n, h⟩
  exact failed h.2.2.2.2.2.2

/-- Saturation and comparison strictness are separate from extraction shape. -/
def certificate [MonoidWithZero A] {B : RepresentationContext P p}
    {D : ExtractionData B A Q R} {U : B.Structure} {answer : Ans0 P p} {n : ℕ}
    (h : NilpotentAt D U answer n) (saturated : ProfileSaturated P p)
    (strict : Strict B.oldView B.newView) : RepresentationProofPackage B U answer where
  saturation := saturated
  strictness := strict
  nonDescent := h.2.2.1
  auditedDescent := h.2.2.2.2
  resolution := h.2.2.2.2.2.1
  audit := h.2.2.2.2.2.2

theorem from_certificate [MonoidWithZero A] {B : RepresentationContext P p}
    (D : ExtractionData B A Q R) {U : B.Structure} {answer : Ans0 P p}
    (W : RepresentationProofPackage B U answer) (n : ℕ) (bound : 2 ≤ n)
    (nilpotent : D.structureRead U ^ n = 0) (extracts : Extracts D U) :
    NilpotentAt D U answer n :=
  ⟨bound, nilpotent, W.nonDescent, extracts, W.auditedDescent⟩

theorem native_validated_profile [MonoidWithZero A]
    {F : NativeLowerProfile.Profile} {Γ₀ : NativeLowerProfile.Scope F}
    {E : SignatureSyntax.ErasedProfile} {B : NativePromotionBridge.Package F Γ₀ E}
    (C : NativePromotionBridge.Raw B) (declaration : NativePromotionBridge.Declaration B)
    (D : ExtractionData B.bridge A Q R) (checked : C.Validated declaration)
    (n : ℕ) (bound : 2 ≤ n) (nilpotent : D.structureRead C.promoted ^ n = 0)
    (extracts : Extracts D C.promoted) :
    NilpotentAt D C.promoted C.answer n ∧
    Claims (NativeLowerProfile.context F) Γ₀ F.theory F.instrument
      (.answer C.answer) PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ C.submission checked.1
  exact ⟨from_certificate D W n bound nilpotent extracts,
    NativePromotionBridge.validated_lower_answer C declaration checked⟩

end Profiles

section Transport
variable {A : Type u} {Q : Type v} {R : Type w}

open NativePromotionBridge NativeTheoryJudgment AuditedErasure in
/-- Source and native instrument universes are independent. Unfolding the
numerical data preserves the original problem, candidates and answer carrier. -/
def numericExtractionData {E : SignatureSyntax.ErasedProfile} (C : RawInstance E)
    (realized : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ realized.transition.lower.Carrier)
    (D : ExtractionData.{u, v, w, _, _, _, _, _, iOriginal, _, _, _, _, _, _, _}
      (P := C.profile) (p := C.problem) C.bridge A Q R) : ExtractionData.{u, v, w, _, _, _, _, _, _, _, _, _, _, _, _, _}
      (P := numericProblem (numericLower C realized carrier) (NativeLowerProfile.emptyScope _))
      (p := ()) (numericBridge C realized carrier) A Q R where
  structureRead := by
    dsimp only [numericBridge, ProfileTransfer.reprofile, numericProblem, numericLower,
      NativeLowerProfile.numericProfile, NativeLowerProfile.numericData]
    change C.bridge.Structure ≃ A
    exact D.structureRead
  lowerEmbed := by
    dsimp only [numericBridge, ProfileTransfer.reprofile, numericProblem, numericLower,
      NativeLowerProfile.numericProfile, NativeLowerProfile.numericData]
    change C.profile.LowerTheory → A
    exact D.lowerEmbed
  lowerLaw := by
    dsimp only [numericBridge, ProfileTransfer.reprofile, numericProblem, numericLower,
      NativeLowerProfile.numericProfile, NativeLowerProfile.numericData]
    change ∀ U : C.bridge.Structure, C.bridge.lowerRepresentable U ↔
      D.structureRead U ∈ Set.range D.lowerEmbed
    exact D.lowerLaw
  formed := D.formed
  audit := D.audit
  expressionRead := by
    dsimp only [numericBridge, ProfileTransfer.reprofile, numericProblem, numericLower,
      NativeLowerProfile.numericProfile, NativeLowerProfile.numericData]
    change C.bridge.Expression ≃ (Q → R)
    exact D.expressionRead
  answerRead := by
    dsimp only [numericBridge, ProfileTransfer.reprofile, numericProblem, numericLower,
      NativeLowerProfile.numericProfile, NativeLowerProfile.numericData]
    change Ans0 C.profile C.problem → Q → R
    exact D.answerRead
  returnsLaw := by
    dsimp only [numericBridge, ProfileTransfer.reprofile, numericProblem, numericLower,
      NativeLowerProfile.numericProfile, NativeLowerProfile.numericData]
    change ∀ expression : C.bridge.Expression, ∀ answer : Ans0 C.profile C.problem,
      C.bridge.returns expression answer ↔ D.expressionRead expression = D.answerRead answer
    exact D.returnsLaw

open NativePromotionBridge NativeTheoryJudgment AuditedErasure in
theorem numeric_profile_iff [MonoidWithZero A] {E : SignatureSyntax.ErasedProfile}
    (C : RawInstance E) (realized : InterfaceRealization C.bridge)
    (carrier : C.profile.LowerTheory ≃ realized.transition.lower.Carrier)
    (D : ExtractionData C.bridge A Q R) (U : C.bridge.Structure)
    (answer : Ans0 C.profile C.problem) (n : ℕ) :
    NilpotentAt (numericExtractionData C realized carrier D) U answer n ↔
      NilpotentAt D U answer n := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ (_ ∧ ProfileAcceptedAnswer (numericProblem
    (numericLower C realized carrier) (NativeLowerProfile.emptyScope _)) () answer ∧ _)) ↔ _
  rw [numeric_answer_iff C realized carrier answer]
  rfl

end Transport
end SixBirdsSAU.Framework.CoefficientProfile
