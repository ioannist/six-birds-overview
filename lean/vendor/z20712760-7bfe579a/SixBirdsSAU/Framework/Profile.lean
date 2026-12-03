import SixBirdsSAU.Framework.Core

/-!
Lower-profile and normal-form vocabulary from the SAU definition bank.
-/

namespace SixBirdsSAU
namespace Framework

/-- Profile labels from the SAU-local notation block. -/
inductive ProfileLabel where
  | RootComp
  | Coeff
  | InvDesc
  | AggInv
  | ObsLed
  | ProjShad
  deriving DecidableEq, Repr

/-- Legacy numerical profile used by the bridge and certificate APIs.
The complete native source tuple is NativeLowerProfile.Profile. -/
structure LowerProblemProfile where
  LowerTheory : Type u
  Instrument : Type v
  Problem : Type w
  Candidate : Problem → Type x
  Answer : Problem → Type y
  Defect : Problem → Type z
  lowerDefect : (p : Problem) → Candidate p → Defect p
  answerDefect : (p : Problem) → Answer p → Defect p
  lowerEvaluation : (p : Problem) → Defect p → Prop
  visibleOrBridged : (p : Problem) → Answer p → Prop
  sourcePolicy : (p : Problem) → Answer p → Prop
  auditPolicy : (p : Problem) → Answer p → Prop
  lowerNonclaims : (p : Problem) → Answer p → Prop

def Cand0 (P : LowerProblemProfile) (p : P.Problem) : Type _ := P.Candidate p

def Ans0 (P : LowerProblemProfile) (p : P.Problem) : Type _ := P.Answer p

def EvalTheta0 (P : LowerProblemProfile) (p : P.Problem) (d : P.Defect p) : Prop :=
  P.lowerEvaluation p d

def CandidatePasses (P : LowerProblemProfile) (p : P.Problem) (s : Cand0 P p) : Prop :=
  EvalTheta0 P p (P.lowerDefect p s)

def AnswerPasses (P : LowerProblemProfile) (p : P.Problem) (a : Ans0 P p) : Prop :=
  EvalTheta0 P p (P.answerDefect p a)

def ProfileSaturated (P : LowerProblemProfile) (p : P.Problem) : Prop :=
  Sat (CandidatePasses P p)

def ProfileAcceptedAnswer (P : LowerProblemProfile) (p : P.Problem) (a : Ans0 P p) : Prop :=
  AcceptedAnswer (P.visibleOrBridged p) (AnswerPasses P p) (P.sourcePolicy p)
    (P.auditPolicy p) (P.lowerNonclaims p) a

/-- Saturation rules out passing candidates; it need not rule out certified returns. -/
theorem no_passing_return_to_candidate (P : LowerProblemProfile) (p : P.Problem)
    (sat : ProfileSaturated P p) (a : Ans0 P p) (pass : AnswerPasses P p a) :
    ¬ ∃ recover : Ans0 P p → Cand0 P p,
      ∀ answer, AnswerPasses P p answer → CandidatePasses P p (recover answer) := by
  rintro ⟨recover, preserves⟩
  exact sat (recover a) (preserves a pass)

def Profile (labels : List ProfileLabel) : Type := {l : ProfileLabel // l ∈ labels}

def NFSAU {α : Type u} (head : α → ProfileLabel) (x : α) : ProfileLabel := head x

structure StrictUsefulTrace where
  Trace : Type u
  Profile : Type v
  trace : Trace
  profile : Profile
  acceptedTrace : Prop
  acceptedTraceProof : acceptedTrace
  saturatedProfile : Prop
  saturatedProfileProof : saturatedProfile
  strictTrace : Prop
  strictTraceProof : strictTrace
  essentialPromotion : Prop
  essentialPromotionProof : essentialPromotion
  strict : Trace → Prop
  useful : Trace → Prop
  witness : strict trace ∧ useful trace

def Head {α : Type u} (h : α → ProfileLabel) (x : α) : ProfileLabel := h x

def Erase {α β : Type u} (f : α → β) (x : α) : β := f x

def Inst {α β : Type u} (f : α → β) (x : α) : β := f x

end Framework
end SixBirdsSAU
