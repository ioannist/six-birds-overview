import SixBirdsSAU.Framework.AuditedErasure
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite

/-!
Finite explanatory bookkeeping over distinct original dependent problems and
recurring typed interpreter templates. Every covered problem has its own actual
submitted evidence, linked by equality of its complete original problem key.
The count is integer subtraction; positivity is not a coverage proof, algorithm,
complexity bound or classification of every source skeleton.
-/
noncomputable section
namespace SixBirdsSAU.Framework.ExplanatoryCompression
open ProfileTransfer SignatureSyntax DeclaredInstrumentJudgment

universe u a b c d e f g h i j k l m n q r

/-- A recurring whole-family interpreter, with no selected material or evidence. -/
structure Template where
  descriptor : ErasedProfile
  schema : Schema.{a, b, c, d, e, f, g, h, i, j, k, l, m, n}
  typing : SignaturePresentation.Family.{u} schema descriptor.profile

/-- Distinctness concerns complete original problems, rather than their names. -/
structure Problems where
  Index : Type q
  profile : Index → LowerProblemProfile.{b, c, d, e, f, g}
  problem : (i : Index) → (profile i).Problem
  distinct : Function.Injective (fun i => problemKey (profile i) (problem i))

variable (D : Problems.{b, c, d, e, f, g, q}) {Key : Type r}
  (registry : Key → Template.{u, a, b, c, d, e, f, g, h, i, j, k, l, m, n})

/-- Submitted evidence is separate from the recurring pure descriptor and template. -/
structure Submissions where
  evidence : (key : Key) → (material : (registry key).schema.Material) →
    SubmittedCertificate ((registry key).schema.bridge material)
      ((registry key).schema.promoted material) ((registry key).schema.answer material)

variable (submissions : Submissions registry)

/-- A selected target retains its own submission and the entire original key. -/
structure Use (i : D.Index) where
  key : Key
  material : (registry key).schema.Material
  sameProblem : problemKey ((registry key).schema.profile material)
    ((registry key).schema.problem material) = problemKey (D.profile i) (D.problem i)
  validated : (submissions.evidence key material).Validated

/-- Coverage is independently submitted evidence for every original target. -/
def Covered : Prop := ∀ i, Nonempty (Use D registry submissions i)

def DistinctSkeletons : Prop := Function.Injective (fun key => (registry key).descriptor)

/-- Literal descriptor identity is declared here; full source profile-isomorphism
recognition is not inferred from syntactic inequality. -/
def Compression [Finite D.Index] [Finite Key] : Prop :=
  DistinctSkeletons registry ∧ Covered D registry submissions ∧ Nat.card Key < Nat.card D.Index

def count (D : Problems) {Key : Type r} (_registry : Key → Template)
    [Finite D.Index] [Finite Key] : ℤ :=
  (Nat.card D.Index : ℤ) - (Nat.card Key : ℤ)

namespace Use
variable {D registry submissions} {i : D.Index} (U : Use D registry submissions i)

def raw : ProfileTransfer.RawInstance (registry U.key).schema :=
  ⟨U.material, submissions.evidence U.key U.material⟩

def target : AuditedErasure.RawInstance (registry U.key).descriptor :=
  AuditedErasure.RawInstance.fromCandidate
    ⟨(registry U.key).descriptor.profile, (registry U.key).schema,
      (registry U.key).typing, U.raw⟩

theorem target_validated : U.target.Validated := U.validated

include U in
theorem original_problem_witness : Nonempty (ProblemWitness.{b, c, d, e, f, g, h, i, j, k, l, m, n} (D.profile i) (D.problem i)) :=
  instantiated_problem_witness (registry U.key).schema _ _
    ⟨⟨U.raw.material, Classical.choice
      (submitted_validated_implies_certificate _ _ _ U.raw.submission U.validated)⟩,
      U.sameProblem⟩

theorem actual_registered_license :
    DeclaredLicense U.target.bridge U.target.promoted U.target.answer := by
  obtain ⟨W⟩ := submitted_validated_implies_certificate _ _ _ U.target.submission U.target_validated
  exact DeclaredInstrumentJudgment.certificate_licensed _ _ _ W

theorem original_expression :
    U.target.typing.decodedExpression = U.target.bridge.expression U.target.promoted :=
  U.target.typing.decoded_expression

theorem evidence_retained (field : CertificateField) :
    (U.target.submission.evidence field).isSome = (U.raw.submission.evidence field).isSome := rfl

end Use

/-- Selecting among actually submitted target witnesses asserts no search bound. -/
def selection (covered : Covered D registry submissions) (i : D.Index) : Use D registry submissions i :=
  Classical.choice (covered i)

theorem coverage_original_witnesses (covered : Covered D registry submissions) :
    ∀ i, Nonempty (ProblemWitness.{b, c, d, e, f, g, h, i, j, k, l, m, n} (D.profile i) (D.problem i)) :=
  fun i => (selection D registry submissions covered i).original_problem_witness

/-- A passing original lower candidate excludes strict SAU coverage of that request. -/
theorem passing_candidate_blocks (i : D.Index)
    (candidate : Cand0 (D.profile i) (D.problem i))
    (passes : CandidatePasses (D.profile i) (D.problem i) candidate) :
    ¬ Covered D registry submissions := by
  intro covered
  obtain ⟨W⟩ := coverage_original_witnesses D registry submissions covered i
  exact W.certificate.saturation candidate passes

/-- Pigeonhole gives reuse for two distinct original dependent problems.
Both selected instances retain their independently checked target evidence. -/
theorem reused_skeleton [Finite D.Index] [Finite Key]
    (covered : Covered D registry submissions) (smaller : Nat.card Key < Nat.card D.Index) :
    ∃ i j, problemKey (D.profile i) (D.problem i) ≠ problemKey (D.profile j) (D.problem j) ∧
      (selection D registry submissions covered i).key = (selection D registry submissions covered j).key ∧
      (selection D registry submissions covered i).target.Validated ∧
      (selection D registry submissions covered j).target.Validated := by
  classical
  letI := Fintype.ofFinite D.Index
  letI := Fintype.ofFinite Key
  have bound : Fintype.card Key < Fintype.card D.Index := by
    simpa only [Nat.card_eq_fintype_card] using smaller
  obtain ⟨i, j, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (selection D registry submissions covered i).key) bound
  exact ⟨i, j, fun equal => different (D.distinct equal), same,
    (selection D registry submissions covered i).target_validated,
    (selection D registry submissions covered j).target_validated⟩

/-- Reuse concerns the actual pure erased descriptors of both validated targets. -/
theorem reused_erased_profiles [Finite D.Index] [Finite Key]
    (covered : Covered D registry submissions) (smaller : Nat.card Key < Nat.card D.Index) :
    ∃ i j, problemKey (D.profile i) (D.problem i) ≠ problemKey (D.profile j) (D.problem j) ∧
      AuditedErasure.erase (selection D registry submissions covered i).target =
        AuditedErasure.erase (selection D registry submissions covered j).target ∧
      (selection D registry submissions covered i).target.Validated ∧
      (selection D registry submissions covered j).target.Validated := by
  obtain ⟨i, j, different, same, checkedI, checkedJ⟩ :=
    reused_skeleton D registry submissions covered smaller
  exact ⟨i, j, different, congrArg (fun key => (registry key).descriptor) same,
    checkedI, checkedJ⟩

theorem count_positive_iff [Finite D.Index] [Finite Key] :
    0 < count D registry ↔ Nat.card Key < Nat.card D.Index := by
  unfold count
  omega

theorem compression_positive [Finite D.Index] [Finite Key]
    (compressed : Compression D registry submissions) : 0 < count D registry :=
  (count_positive_iff D registry).mpr compressed.2.2

/-- Missing a target cannot be repaired by a positive numerical difference. -/
theorem uncovered_blocks [Finite D.Index] [Finite Key]
    (i : D.Index) (missing : IsEmpty (Use D registry submissions i)) : ¬ Compression D registry submissions := by
  intro compressed
  letI := missing
  obtain ⟨U⟩ := compressed.2.1 i
  exact isEmptyElim U

theorem empty_registry_blocks [Nonempty D.Index] (empty : IsEmpty Key) : ¬ Covered D registry submissions := by
  intro covered
  letI := empty
  obtain ⟨i⟩ := ‹Nonempty D.Index›
  obtain ⟨U⟩ := covered i
  exact isEmptyElim U.key

end SixBirdsSAU.Framework.ExplanatoryCompression
end
