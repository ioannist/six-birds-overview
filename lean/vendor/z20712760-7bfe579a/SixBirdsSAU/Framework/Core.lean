import SixBirdsSAU.Terminology

/-!
Core SAU records from `research_assets/SAU_Definition_Bank_v0_1.tex`.
-/

namespace SixBirdsSAU
namespace Framework

/-- Source label `def:sau-roles`. -/
abbrev PrimitiveRole := SixBirdsIII.Primitive

/-- Source label `def:sau-theory-package`: `mathcal T = (Z,f,Sigma_f,E,mathcal A)`. -/
structure TheoryPackage where
  Carrier : Type u
  Observation : Type v
  Completion : Type w
  lens : Carrier → Observation
  expressiveContent : (Carrier → Prop) → Prop
  expressiveSound : ∀ distinction, expressiveContent distinction →
    ∃ visible : Observation → Prop, ∀ z, distinction z ↔ visible (lens z)
  completion : Carrier → Completion
  auditFunctional : Completion → Prop

/-- Visibility values for the instrument field `vis_I`. -/
inductive Visibility where
  | visible
  | suppressed
  | outside
  | unknown
  deriving DecidableEq, Repr

/-- Source label `def:sau-instrument`. -/
structure Instrument where
  Theory : Type u
  Claim : Type v
  Bridge : Type w
  vis : Claim → Visibility
  theta : Claim → Prop
  bridgePolicy : Bridge → Prop
  auditPolicy : Claim → Prop
  sourcePolicy : Claim → Prop
  nonclaimRegister : Claim → Prop

/-- Paper-local claim judgement context `Gamma; mathcal T; I`. -/
structure ClaimContext where
  Gamma : Type u
  Theory : Type v
  Instrument : Type w
  Claim : Type x
  accepts : Gamma → Theory → Instrument → Claim → Prop

def Claims (ctx : ClaimContext) (gamma : ctx.Gamma) (theory : ctx.Theory)
    (instrument : ctx.Instrument) (claim : ctx.Claim) (status : PaperClaimStatus) : Prop :=
  ctx.accepts gamma theory instrument claim ∧ status = PaperClaimStatus.accepted

/-- Source label `def:sau-overread`. -/
def NoOverreading {Claim : Type u} (available : Claim → Prop) (claimed : Claim → Prop) : Prop :=
  ∀ c, claimed c → available c

/-- Source label `def:sau-accepted-answer`. -/
def AcceptedAnswer {Answer : Type u}
    (visibleOrBridged thresholdPasses sourcePolicy auditPolicy respectsNonclaims : Answer → Prop)
    (a : Answer) : Prop :=
  visibleOrBridged a ∧ thresholdPasses a ∧ sourcePolicy a ∧ auditPolicy a ∧ respectsNonclaims a

/-- Source labels `def:sau-audited-desc-expression` and audit-gate notation. -/
structure AuditedDescentExpression
    {Bridge : Type u} {Expression : Type v} {LowerAnswer : Type w} {Claim : Type x}
    {Source : Type y}
    (descends : Bridge → Expression → LowerAnswer → Prop)
    (accepted : LowerAnswer → Prop) (gate : Bridge → PaperGateStatus)
    (available claimed permitted : Claim → Prop)
    (declaredSources usedSources : Source → Prop)
    (withinScope : LowerAnswer → Prop) where
  bridge : Bridge
  expression : Expression
  descendedAnswer : LowerAnswer
  descentProof : descends bridge expression descendedAnswer
  answerMembershipProof : accepted descendedAnswer
  auditPasses : gate bridge = PaperGateStatus.pass
  noOverreadProof : NoOverreading available claimed
  noSmugglingProof : NoOverreading declaredSources usedSources
  nonclaimProof : NoOverreading permitted claimed
  nonclaimScopedProof : withinScope descendedAnswer

/-- Saturation excludes every candidate passing the declared test. -/
def Sat {α : Type u} (passes : α → Prop) : Prop := ∀ x, ¬ passes x

/-- Strictness is a split pair at the declared old and promoted interfaces. -/
def Strict {State : Type u} {Old : Type v} {New : Type w}
    (old : State → Old) (promoted : State → New) : Prop :=
  ∃ a b, old a = old b ∧ promoted a ≠ promoted b

theorem Strict.noFactor {State : Type u} {Old : Type v} {New : Type w}
    {old : State → Old} {promoted : State → New} (h : Strict old promoted) :
    ¬ ∃ lower : Old → New, ∀ s, promoted s = lower (old s) := by
  obtain ⟨a, b, same, different⟩ := h
  rintro ⟨lower, commutes⟩
  apply different
  rw [commutes a, same, ← commutes b]

inductive DiagSAU where
  | ok
  | blocked
  | outsideScope
  | nonclaim
  deriving DecidableEq, Repr

end Framework
end SixBirdsSAU
