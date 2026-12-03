import SixBirdsSAU.Framework.Certificate
import SixBirdsSAU.Framework.RepresentationCertificate

namespace SixBirdsSAU.Framework

/-- Regard an exact update as a representation without changing its operation,
selected expression, returned answer, or any claim/source policy. -/
def updateRepresentation {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) : RepresentationContext P p where
  State := B.State
  Old := B.Lower
  New := B.PromotedView
  Structure := B.State → B.State
  Expression := B.State → B.State
  Claim := B.Claim
  Source := B.Source
  oldView := B.shadow
  newView := B.promotedView
  expression := B.expression
  lowerRepresentable U := ∃ lower : B.Lower → B.Lower, ∀ s,
    B.shadow (U s) = lower (B.shadow s)
  returns expression a := ∀ s, B.shadow (expression s) = B.lowerReturn a (B.shadow s)
  available := B.available
  permitted := B.permitted
  claimed := B.claimed
  declaredSources := B.declaredSources
  usedSources := B.usedSources
  admissible := B.admissible
  gate := B.gate

def updateRepresentationCertificate {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (W : ProofPackage B U a) : RepresentationProofPackage (updateRepresentation B) U a where
  saturation := W.saturation
  strictness := W.strictness
  nonDescent := W.nonDescent
  auditedDescent := W.auditedDescent
  resolution := W.resolution
  audit := W.audit

theorem update_representation_sau_iff {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p) :
    RepresentationSAU (updateRepresentation B) U a ↔ SAU B U a := by
  constructor
  · rintro ⟨W⟩
    exact ⟨⟨W.saturation, W.strictness, W.nonDescent, W.auditedDescent, W.resolution, W.audit⟩⟩
  · rintro ⟨W⟩
    exact ⟨updateRepresentationCertificate W⟩

/-- The source projection has six fixed typed targets, all indexed by the same
profile, context, promoted structure and returned answer. -/
structure SixFieldProjection {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) : Type where
  SatW : ProfileSaturated P p
  StrictW : Strict B.oldView B.newView
  NonDescW : ¬ B.lowerRepresentable U
  DescW : B.AuditedReturn U a
  SolveW : ProfileAcceptedAnswer P p a
  AuditW : B.AuditPasses U a

def sixFieldProjection {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {U : B.Structure} {a : Ans0 P p}
    (W : RepresentationProofPackage B U a) : SixFieldProjection B U a :=
  ⟨W.saturation, W.strictness, W.nonDescent, W.auditedDescent, W.resolution, W.audit⟩

theorem six_field_projection_iff_certificate {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p) :
    Nonempty (SixFieldProjection B U a) ↔ RepresentationSAU B U a := by
  constructor
  · rintro ⟨W⟩
    exact ⟨⟨W.SatW, W.StrictW, W.NonDescW, W.DescW, W.SolveW, W.AuditW⟩⟩
  · rintro ⟨W⟩
    exact ⟨sixFieldProjection W⟩

/-- Exact update adaptation preserves failure of the same non-descent target. -/
theorem descended_update_has_no_projection {P : LowerProblemProfile} {p : P.Problem}
    (B : UpdateContext P p) (U : B.State → B.State) (a : Ans0 P p)
    (descends : ∃ lower : B.Lower → B.Lower, ∀ s,
      B.shadow (U s) = lower (B.shadow s)) :
    ¬ Nonempty (SixFieldProjection (updateRepresentation B) U a) := by
  rintro ⟨W⟩
  exact W.NonDescW descends

end SixBirdsSAU.Framework
