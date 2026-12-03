import SixBirdsSAU.Framework.Profile

/-!
Representation profiles cover roots, coefficient audits, and obstruction
certificates as well as update profiles. The representability and return
relations are declared on actual objects; no conclusion is stored as an
unrelated proposition slot.
-/

namespace SixBirdsSAU.Framework

structure RepresentationContext (P : LowerProblemProfile) (p : P.Problem) where
  State : Type u
  Old : Type v
  New : Type w
  Structure : Type x
  Expression : Type y
  Claim : Type z
  Source : Type q
  oldView : State → Old
  newView : State → New
  expression : Structure → Expression
  lowerRepresentable : Structure → Prop
  returns : Expression → Ans0 P p → Prop
  available : Claim → Prop
  permitted : Claim → Prop
  claimed : Structure → Ans0 P p → Claim → Prop
  declaredSources : Source → Prop
  usedSources : Structure → Ans0 P p → Source → Prop
  admissible : Structure → Prop
  gate : Structure → Ans0 P p → PaperGateStatus

def RepresentationContext.AuditPasses {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) : Prop :=
  B.admissible U ∧ B.gate U a = PaperGateStatus.pass ∧
    NoOverreading B.available (B.claimed U a) ∧
    NoOverreading B.declaredSources (B.usedSources U a) ∧
    NoOverreading B.permitted (B.claimed U a)

def RepresentationContext.AuditedReturn {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) : Prop :=
  B.returns (B.expression U) a ∧ ProfileAcceptedAnswer P p a ∧ B.AuditPasses U a

structure RepresentationProofPackage {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) where
  saturation : ProfileSaturated P p
  strictness : Strict B.oldView B.newView
  nonDescent : ¬ B.lowerRepresentable U
  auditedDescent : B.AuditedReturn U a
  resolution : ProfileAcceptedAnswer P p a
  audit : B.AuditPasses U a

def RepresentationSAU {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) : Prop :=
  Nonempty (RepresentationProofPackage B U a)

theorem representation_soundness {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {U : B.Structure} {a : Ans0 P p}
    (W : RepresentationProofPackage B U a) :
    ProfileSaturated P p ∧ ProfileAcceptedAnswer P p a ∧
      Strict B.oldView B.newView ∧ ¬ B.lowerRepresentable U ∧ B.AuditedReturn U a :=
  ⟨W.saturation, W.resolution, W.strictness, W.nonDescent, W.auditedDescent⟩

end SixBirdsSAU.Framework
