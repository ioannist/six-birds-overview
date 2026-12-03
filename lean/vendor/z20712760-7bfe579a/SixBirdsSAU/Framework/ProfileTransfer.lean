import SixBirdsSAU.Framework.TypedProfile
import SixBirdsSAU.Framework.CaseProjection
import SixBirdsSAU.Framework.DeclaredInstrumentJudgment

/-!
Dependent operational profile templates for representation mechanisms. Every
slot is determined by the same material, lower problem, bridge, structure and
answer. Erasure discards a material instance, retaining the interpretation of
its dependent slots. This extends the exact-update construction to coefficient,
invariant and obstruction returns as well.

Submitted evidence, mathematical validity, and declared instrument readiness
are distinct. A shared template supplies no target proof. The registered
mathematical instrument is constructed; arbitrary instruments retain explicit
policy premises. Coverage is over actual problems, with an equality of the
entire dependent problem key, not merely profile names.

These are semantic interpreter templates. Full erasure to a symbolic grammar
that also abstracts any substrate constants in an interpreter remains separate.
-/

namespace SixBirdsSAU.Framework.ProfileTransfer

open DeclaredInstrumentJudgment

universe a b c d e f g h i j k l m n

structure Schema where
  Material : Type a
  profile : Material → LowerProblemProfile.{b, c, d, e, f, g}
  problem : (m : Material) → (profile m).Problem
  bridge : (m : Material) → RepresentationContext.{n, h, b, c, d, e, f, g, i, j, k, l, m}
    (profile m) (problem m)
  promoted : (m : Material) → (bridge m).Structure
  answer : (m : Material) → Ans0 (profile m) (problem m)

variable (S : Schema) (m : S.Material)

abbrev Schema.ProblemType := (S.profile m).Problem
def Schema.Saturation : Prop := ProfileSaturated (S.profile m) (S.problem m)
def Schema.Strictness : Prop := Strict (S.bridge m).oldView (S.bridge m).newView
abbrev Schema.HiddenType := {U : (S.bridge m).Structure // ¬ (S.bridge m).lowerRepresentable U}
abbrev Schema.ExpressionType := (S.bridge m).Expression
def Schema.selectedExpression : S.ExpressionType m := (S.bridge m).expression (S.promoted m)
def Schema.Descent : Prop := (S.bridge m).AuditedReturn (S.promoted m) (S.answer m)
def Schema.Resolution : Prop := ProfileAcceptedAnswer (S.profile m) (S.problem m) (S.answer m)
def Schema.Audit : Prop := (S.bridge m).AuditPasses (S.promoted m) (S.answer m)
def Schema.Nonclaim : Prop :=
  (S.profile m).lowerNonclaims (S.problem m) (S.answer m) ∧
    NoOverreading (S.bridge m).permitted ((S.bridge m).claimed (S.promoted m) (S.answer m))

def Schema.FieldPasses (field : CertificateField) : Prop :=
  (S.bridge m).FieldPasses (S.promoted m) (S.answer m) field

/-- Raw submitted proof evidence; absent fields do not refute their targets. -/
structure RawInstance (S : Schema) where
  material : S.Material
  submission : SubmittedCertificate (S.bridge material) (S.promoted material) (S.answer material)

def RawInstance.Validated {S : Schema} (C : RawInstance S) : Prop := C.submission.Validated

structure CertifiedInstance (S : Schema) where
  material : S.Material
  certificate : RepresentationProofPackage (S.bridge material) (S.promoted material) (S.answer material)

def CertifiedInstance.submitted {S : Schema} (C : CertifiedInstance S) : RawInstance S :=
  ⟨C.material, C.certificate.submission⟩

theorem submitted_certificate_validated {S : Schema} (C : CertifiedInstance S) :
    C.submitted.Validated :=
  proof_package_submission_validated _ _ _ C.certificate

/-- Discard the chosen material value and submission, retaining the interpreter. -/
def erase (C : (S : Schema) × RawInstance S) : Schema := C.1

/-- Exact-update templates embed without changing any selected operation or policy. -/
def fromUpdate (S : TypedProfile.Skeleton) : Schema where
  Material := S.Material
  profile := S.profile
  problem := S.problem
  bridge := fun m => updateRepresentation (S.bridge m)
  promoted := S.update
  answer := S.answer

def fromUpdateInstance {S : TypedProfile.Skeleton} (C : TypedProfile.ValidatedInstance S) :
    CertifiedInstance (fromUpdate S) :=
  ⟨C.material, updateRepresentationCertificate C.certificate⟩

/-- Reindex an existing bridge to an actual target answer domain. Every
operation, expression, view, gate and claim/source policy is retained. -/
def reprofile {P : LowerProblemProfile} {p : P.Problem}
    (B : RepresentationContext P p) (Q : LowerProblemProfile) (q : Q.Problem)
    (read : Ans0 Q q → Ans0 P p) : RepresentationContext Q q where
  State := B.State
  Old := B.Old
  New := B.New
  Structure := B.Structure
  Expression := B.Expression
  Claim := B.Claim
  Source := B.Source
  oldView := B.oldView
  newView := B.newView
  expression := B.expression
  lowerRepresentable := B.lowerRepresentable
  returns := fun e a => B.returns e (read a)
  available := B.available
  permitted := B.permitted
  claimed := fun U a => B.claimed U (read a)
  declaredSources := B.declaredSources
  usedSources := fun U a => B.usedSources U (read a)
  admissible := B.admissible
  gate := fun U a => B.gate U (read a)

/-- Reindexing does not manufacture target saturation or answer acceptance. -/
def reprofileCertificate {P Q : LowerProblemProfile} {p : P.Problem} {q : Q.Problem}
    {B : RepresentationContext P p} {U : B.Structure} {a : Ans0 P p}
    (W : RepresentationProofPackage B U a) (read : Ans0 Q q → Ans0 P p)
    (answer : Ans0 Q q) (same : read answer = a)
    (saturation : ProfileSaturated Q q) (resolution : ProfileAcceptedAnswer Q q answer) :
    RepresentationProofPackage (reprofile B Q q read) U answer := by
  have audit : (reprofile B Q q read).AuditPasses U answer := by
    change B.AuditPasses U (read answer)
    rw [same]
    exact W.audit
  have returned : (reprofile B Q q read).returns
      ((reprofile B Q q read).expression U) answer := by
    change B.returns (B.expression U) (read answer)
    rw [same]
    exact W.auditedDescent.1
  exact ⟨saturation, W.strictness, W.nonDescent, ⟨returned, resolution, audit⟩, resolution, audit⟩

theorem validated_target_certificate {S : Schema} (C : RawInstance S)
    (checked : C.Validated) :
    RepresentationSAU (S.bridge C.material) (S.promoted C.material) (S.answer C.material) :=
  submitted_validated_implies_certificate _ _ _ C.submission checked

theorem validated_target_slots {S : Schema} (C : RawInstance S) (checked : C.Validated) :
    S.Saturation C.material ∧ S.Strictness C.material ∧
    (¬ (S.bridge C.material).lowerRepresentable (S.promoted C.material)) ∧
    S.Descent C.material ∧ S.Resolution C.material ∧ S.Audit C.material ∧ S.Nonclaim C.material := by
  obtain ⟨W⟩ := validated_target_certificate C checked
  exact ⟨W.saturation, W.strictness, W.nonDescent, W.auditedDescent,
    W.resolution, W.audit, W.resolution.2.2.2.2, W.audit.2.2.2.2⟩

structure TransferPlan (S : Schema) where
  source : CertifiedInstance S
  target : RawInstance S

def TransferPlan.Validated {S : Schema} (T : TransferPlan S) : Prop := T.target.Validated

/-- The construction consumes only target evidence. Source identity plays no role. -/
theorem transfer_mathematical_soundness {S : Schema} (T : TransferPlan S)
    (checked : T.Validated) :
    RepresentationSAU (S.bridge T.target.material) (S.promoted T.target.material) (S.answer T.target.material) ∧
    RepresentationUseful (S.bridge T.target.material) := by
  have target := validated_target_certificate T.target checked
  exact ⟨target, S.promoted T.target.material, S.answer T.target.material, target⟩

theorem transfer_registered_license {S : Schema} (T : TransferPlan S) (checked : T.Validated) :
    DeclaredLicense (S.bridge T.target.material) (S.promoted T.target.material) (S.answer T.target.material) :=
  validated_submission_licensed _ _ _ T.target.submission checked

/-- All actual declared policies are checked separately from field truth. -/
def InstrumentReady {S : Schema} (C : RawInstance S)
    (Γ : Scope (S.bridge C.material)) (I : InstrumentFor (S.bridge C.material)) : Prop :=
  (∀ field, field ∈ Γ.ledger.fields ∧
    I.Checks (S.promoted C.material) Γ (.field field)) ∧
    I.Checks (S.promoted C.material) Γ .useful

theorem transfer_declared_license {S : Schema} (T : TransferPlan S) (checked : T.Validated)
    (Γ : Scope (S.bridge T.target.material)) (I : InstrumentFor (S.bridge T.target.material))
    (policies : InstrumentReady T.target Γ I) :
    Claims (context (S.bridge T.target.material) (S.promoted T.target.material) (S.answer T.target.material))
      Γ (S.bridge T.target.material) I .useful PaperClaimStatus.accepted := by
  obtain ⟨W⟩ := validated_target_certificate T.target checked
  have truth := (representation_iff_all_fields _ _ _).mp ⟨W⟩
  apply (useful_accepted_iff _ _ _ Γ I).mpr
  refine ⟨?_, policies.2⟩
  intro field
  exact ⟨⟨rfl, (policies.1 field).1, truth field, (policies.1 field).2⟩, rfl⟩

/-- A judgment about this submitted package retains its evidence requirement.
It is distinct from existence of mathematical proof evidence elsewhere. -/
def submissionContext {S : Schema} (C : RawInstance S) : ClaimContext where
  Gamma := Scope (S.bridge C.material)
  Theory := RepresentationContext (S.profile C.material) (S.problem C.material)
  Instrument := InstrumentFor (S.bridge C.material)
  Claim := InstrumentLicensing.Claim (S.bridge C.material).Claim
  accepts Γ theory I claim :=
    (match claim with
      | .field field => (C.submission.evidence field).isSome = true
      | .useful => C.Validated
      | .lower _ => (C.submission.evidence .audit).isSome = true) ∧
    theory = S.bridge C.material ∧
    DeclaredInstrumentJudgment.accepted (S.bridge C.material)
      (S.promoted C.material) (S.answer C.material) Γ I claim

theorem unvalidated_submission_blocks_license {S : Schema} (C : RawInstance S)
    (missing : ¬ C.Validated) (Γ : Scope (S.bridge C.material))
    (I : InstrumentFor (S.bridge C.material)) :
    ¬ Claims (submissionContext C) Γ (S.bridge C.material) I .useful PaperClaimStatus.accepted := by
  intro licensed
  exact missing licensed.1.1

theorem submitted_registered_license {S : Schema} (C : RawInstance S) (checked : C.Validated) :
    Claims (submissionContext C) (certificateScope (S.bridge C.material) (S.promoted C.material) (S.answer C.material))
      (S.bridge C.material) (canonicalInstrument (S.bridge C.material) (S.promoted C.material) (S.answer C.material))
      .useful PaperClaimStatus.accepted := by
  have licensed := validated_submission_licensed _ _ _ C.submission checked
  exact ⟨⟨checked, licensed.1⟩, rfl⟩

def emptyTarget (S : Schema) (material : S.Material) : RawInstance S :=
  ⟨material, emptySubmission _ _ _⟩

/-- Reusing a source name/template does not certify an empty target submission,
under any declared instrument. This does not refute the target's mathematics. -/
theorem invalid_name_transfer {S : Schema} (_source : CertifiedInstance S)
    (material : S.Material) (Γ : Scope (S.bridge material)) (I : InstrumentFor (S.bridge material)) :
    ¬ Claims (submissionContext (emptyTarget S material)) Γ (S.bridge material) I
      .useful PaperClaimStatus.accepted := by
  intro licensed
  have validated : (emptyTarget S material).Validated := licensed.1.1
  have present := validated .saturation
  change false = true at present
  cases present

def problemKey (P : LowerProblemProfile) (p : P.Problem) :
    (Q : LowerProblemProfile) × Q.Problem := ⟨P, p⟩

/-- Realizing a problem retains its profile, threshold, candidate class and problem index. -/
def InstantiatedAt (S : Schema) (P : LowerProblemProfile) (p : P.Problem) : Prop :=
  ∃ C : CertifiedInstance S, problemKey (S.profile C.material) (S.problem C.material) = problemKey P p

/-- The witness is indexed by the original problem, including its actual answer domain. -/
structure ProblemWitness (P : LowerProblemProfile.{b, c, d, e, f, g}) (p : P.Problem) where
  bridge : RepresentationContext.{n, h, b, c, d, e, f, g, i, j, k, l, m} P p
  promoted : bridge.Structure
  answer : Ans0 P p
  certificate : RepresentationProofPackage bridge promoted answer

theorem instantiated_problem_witness (S : Schema.{a, b, c, d, e, f, g, h, i, j, k, l, m, n})
    (P : LowerProblemProfile.{b, c, d, e, f, g}) (p : P.Problem)
    (instanceAt : InstantiatedAt S P p) : Nonempty (ProblemWitness.{b, c, d, e, f, g, h, i, j, k, l, m, n} P p) := by
  obtain ⟨C, sameProblem⟩ := instanceAt
  have witness : Nonempty (ProblemWitness.{b, c, d, e, f, g, h, i, j, k, l, m, n}
      (S.profile C.material) (S.problem C.material)) :=
    ⟨⟨S.bridge C.material, S.promoted C.material, S.answer C.material, C.certificate⟩⟩
  have transport := congrArg (fun key : (Q : LowerProblemProfile) × Q.Problem =>
    Nonempty (ProblemWitness.{b, c, d, e, f, g, h, i, j, k, l, m, n} key.1 key.2)) sameProblem
  exact transport.mp witness

/-- Source coverage has a witness for each actual problem, not each enum label. -/
def Coverage (registry : List Schema) {Q : Type v}
    (profile : Q → LowerProblemProfile) (problem : (q : Q) → (profile q).Problem) : Prop :=
  ∀ q, ∃ S, S ∈ registry ∧ InstantiatedAt S (profile q) (problem q)

theorem coverage_problem_witnesses (registry : List Schema.{a, b, c, d, e, f, g, h, i, j, k, l, m, n})
    {Q : Type v} (profile : Q → LowerProblemProfile.{b, c, d, e, f, g})
    (problem : (q : Q) → (profile q).Problem)
    (covered : Coverage registry profile problem) :
    ∀ q, Nonempty (ProblemWitness.{b, c, d, e, f, g, h, i, j, k, l, m, n} (profile q) (problem q)) := by
  intro q
  obtain ⟨S, _, realized⟩ := covered q
  exact instantiated_problem_witness S _ _ realized

/-- A passing lower candidate at one original problem blocks every registry
from covering that family, even if all its profile names are represented. -/
theorem passing_problem_blocks_coverage (registry : List Schema) {Q : Type v}
    (profile : Q → LowerProblemProfile) (problem : (q : Q) → (profile q).Problem)
    (q : Q) (candidate : Cand0 (profile q) (problem q))
    (passes : CandidatePasses (profile q) (problem q) candidate) :
    ¬ Coverage registry profile problem := by
  intro covered
  obtain ⟨W⟩ := coverage_problem_witnesses registry profile problem covered q
  exact W.certificate.saturation candidate passes

theorem coverage_registered_license (registry : List Schema) {Q : Type v}
    (profile : Q → LowerProblemProfile) (problem : (q : Q) → (profile q).Problem)
    (covered : Coverage registry profile problem) :
    ∀ q, ∃ S, S ∈ registry ∧ ∃ C : CertifiedInstance S,
      problemKey (S.profile C.material) (S.problem C.material) = problemKey (profile q) (problem q) ∧
      RepresentationUseful (S.bridge C.material) ∧
      DeclaredLicense (S.bridge C.material) (S.promoted C.material) (S.answer C.material) := by
  intro q
  obtain ⟨S, listed, C, sameProblem⟩ := covered q
  exact ⟨S, listed, C, sameProblem,
    ⟨S.promoted C.material, S.answer C.material, ⟨C.certificate⟩⟩,
    certificate_licensed _ _ _ C.certificate⟩

theorem empty_registry_cannot_cover {Q : Type v} [Nonempty Q]
    (profile : Q → LowerProblemProfile) (problem : (q : Q) → (profile q).Problem) :
    ¬ Coverage [] profile problem := by
  intro covered
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨S, listed, _⟩ := covered q
  simp at listed

end SixBirdsSAU.Framework.ProfileTransfer
