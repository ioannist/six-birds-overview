import SixBirdsSAU.Framework.Descent

/-!
Typed certificates for exact-update profiles. Candidate tests and answer tests
share a declared defect type, but act on separate domains. Audit policies are
explicit inputs; this module proves no domain fact on behalf of those policies.
-/

namespace SixBirdsSAU.Framework

structure UpdateContext (P : LowerProblemProfile) (p : P.Problem) where
  State : Type u
  Lower : Type v
  PromotedView : Type w
  Claim : Type x
  Source : Type y
  shadow : State → Lower
  promotedView : State → PromotedView
  expression : (State → State) → State → State
  lowerReturn : Ans0 P p → Lower → Lower
  available : Claim → Prop
  permitted : Claim → Prop
  claimed : (State → State) → Ans0 P p → Claim → Prop
  declaredSources : Source → Prop
  usedSources : (State → State) → Ans0 P p → Source → Prop
  admissible : (State → State) → Prop
  gate : (State → State) → Ans0 P p → PaperGateStatus

def UpdateContext.NonDesc {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) : Prop :=
  ¬ ∃ lower : B.Lower → B.Lower, ∀ s, B.shadow (U s) = lower (B.shadow s)

def UpdateContext.Desc {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p) : Prop :=
  ∀ s, B.shadow (B.expression U s) = B.lowerReturn a (B.shadow s)

def UpdateContext.AuditPasses {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p) : Prop :=
  B.admissible U ∧ B.gate U a = PaperGateStatus.pass ∧
    NoOverreading B.available (B.claimed U a) ∧
    NoOverreading B.declaredSources (B.usedSources U a) ∧
    NoOverreading B.permitted (B.claimed U a)

def UpdateContext.AuditedReturn {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p) : Prop :=
  B.Desc U a ∧ ProfileAcceptedAnswer P p a ∧ B.AuditPasses U a

/-- All six fields concern the same profile, update, expression and answer. -/
structure ProofPackage {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p) where
  saturation : ProfileSaturated P p
  strictness : Strict B.shadow B.promotedView
  nonDescent : B.NonDesc U
  auditedDescent : B.AuditedReturn U a
  resolution : ProfileAcceptedAnswer P p a
  audit : B.AuditPasses U a

def SAU {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p) : Prop :=
  Nonempty (ProofPackage B U a)

/-- Logical validation; this is not a decision procedure for arbitrary policies. -/
def ValSAU {P : LowerProblemProfile} {p : P.Problem} {B : UpdateContext P p}
    {U : B.State → B.State} {a : Ans0 P p} (_W : ProofPackage B U a) : Prop :=
  ProfileSaturated P p ∧ Strict B.shadow B.promotedView ∧ B.NonDesc U ∧
    B.AuditedReturn U a ∧ ProfileAcceptedAnswer P p a ∧ B.AuditPasses U a

theorem ProofPackage.validated {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (W : ProofPackage B U a) : ValSAU W :=
  ⟨W.saturation, W.strictness, W.nonDescent, W.auditedDescent, W.resolution, W.audit⟩

def Useful {P : LowerProblemProfile} {p : P.Problem} (B : UpdateContext P p) : Prop :=
  ∃ U a, SAU B U a

/-- Soundness unpacks typed obligations, rather than assuming a usefulness claim. -/
theorem certificate_soundness {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (W : ProofPackage B U a) :
    ProfileSaturated P p ∧ ProfileAcceptedAnswer P p a ∧
      Strict B.shadow B.promotedView ∧ B.NonDesc U ∧ B.AuditedReturn U a ∧ Useful B :=
  ⟨W.saturation, W.resolution, W.strictness, W.nonDescent, W.auditedDescent,
    U, a, ⟨W⟩⟩

end SixBirdsSAU.Framework
