import SixBirdsSAU.Framework.RepresentationCertificate
import Mathlib.Logic.Equiv.Defs

/-!
The ordered-pair fragment keeps whole expressions and answers, and derives
component audit obligations from the actual compound audit. Its component
profile predicates need their own primitive interpretation. Global saturation
and strictness are separate obligations on the unchanged compound problem.
-/
namespace SixBirdsSAU.Framework.ProductProfile

variable {P : LowerProblemProfile} {P₁ : LowerProblemProfile} {P₂ : LowerProblemProfile} {p : P.Problem}
  {p₁ : P₁.Problem} {p₂ : P₂.Problem}
  (B : RepresentationContext P p)
  (B₁ : RepresentationContext P₁ p₁) (B₂ : RepresentationContext P₂ p₂)

structure PairData where
  structureLeft : B.Structure → B₁.Structure
  structureRight : B.Structure → B₂.Structure
  expressionRead : B.Expression ≃ (B₁.Expression × B₂.Expression)
  answerRead : Ans0 P p ≃ (Ans0 P₁ p₁ × Ans0 P₂ p₂)
  expressionLaw : ∀ U, expressionRead (B.expression U) =
    (B₁.expression (structureLeft U), B₂.expression (structureRight U))
  returnsLaw : ∀ e a, B.returns e a ↔
    B₁.returns (expressionRead e).1 (answerRead a).1 ∧
    B₂.returns (expressionRead e).2 (answerRead a).2
  acceptedLeft : ∀ a, ProfileAcceptedAnswer P p a →
    ProfileAcceptedAnswer P₁ p₁ (answerRead a).1
  acceptedRight : ∀ a, ProfileAcceptedAnswer P p a →
    ProfileAcceptedAnswer P₂ p₂ (answerRead a).2
  auditComponents : ∀ U a, B.AuditPasses U a →
    B₁.AuditPasses (structureLeft U) (answerRead a).1 ∧
    B₂.AuditPasses (structureRight U) (answerRead a).2

variable {B B₁ B₂}

/-- Both predicates refer to the actual selected component structures and
answers. Primitive recognition is explicit, rather than inferred from labels. -/
def OrderedPairAt (D : PairData B B₁ B₂)
    (left : B₁.Structure → Ans0 P₁ p₁ → Prop)
    (right : B₂.Structure → Ans0 P₂ p₂ → Prop)
    (U : B.Structure) (a : Ans0 P p) : Prop :=
  left (D.structureLeft U) (D.answerRead a).1 ∧
    right (D.structureRight U) (D.answerRead a).2 ∧ B.AuditedReturn U a

theorem component_audited_returns (D : PairData B B₁ B₂)
    {U : B.Structure} {a : Ans0 P p} (returned : B.AuditedReturn U a) :
    B₁.AuditedReturn (D.structureLeft U) (D.answerRead a).1 ∧
    B₂.AuditedReturn (D.structureRight U) (D.answerRead a).2 := by
  have expressions := (D.returnsLaw _ _).mp returned.1
  rw [D.expressionLaw] at expressions
  have audits := D.auditComponents U a returned.2.2
  exact ⟨⟨expressions.1, D.acceptedLeft a returned.2.1, audits.1⟩,
    ⟨expressions.2, D.acceptedRight a returned.2.1, audits.2⟩⟩

theorem failed_component_blocks (D : PairData B B₁ B₂)
    (left : B₁.Structure → Ans0 P₁ p₁ → Prop)
    (right : B₂.Structure → Ans0 P₂ p₂ → Prop)
    (U : B.Structure) (a : Ans0 P p)
    (failed : ¬ B₁.AuditPasses (D.structureLeft U) (D.answerRead a).1 ∨
      ¬ B₂.AuditPasses (D.structureRight U) (D.answerRead a).2) :
    ¬ OrderedPairAt D left right U a := by
  intro h
  have audits := D.auditComponents U a h.2.2.2.2
  rcases failed with bad | bad
  · exact bad audits.1
  · exact bad audits.2

/-- The full original compound candidate class is retained. Component
certificates do not supply this separate global saturation premise. -/
def certificate (D : PairData B B₁ B₂)
    {left : B₁.Structure → Ans0 P₁ p₁ → Prop}
    {right : B₂.Structure → Ans0 P₂ p₂ → Prop}
    {U : B.Structure} {a : Ans0 P p}
    (h : OrderedPairAt D left right U a)
    (saturated : ProfileSaturated P p) (strict : Strict B.oldView B.newView)
    (nonDescent : ¬ B.lowerRepresentable U) : RepresentationProofPackage B U a where
  saturation := saturated
  strictness := strict
  nonDescent := nonDescent
  auditedDescent := h.2.2
  resolution := h.2.2.2.1
  audit := h.2.2.2.2

theorem passing_compound_candidate_blocks
    (U : B.Structure) (a : Ans0 P p) (candidate : Cand0 P p)
    (passes : CandidatePasses P p candidate) : ¬ RepresentationSAU B U a := by
  rintro ⟨W⟩
  exact W.saturation candidate passes

end SixBirdsSAU.Framework.ProductProfile
