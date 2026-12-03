import SixBirdsSAU.Framework.SignatureSyntax
import Mathlib.Logic.Equiv.Prod

/-!
Family typing and presentation maps for arbitrary finite signatures. The formal
signature and expression body remain after the material schema is erased.
Interpretation equations, original constructor/answer identities and actual
submitted proof fields are preserved. The comparison uses a shared signature
and obligation grammar; signature relabelling and dependent type syntax remain
separate mathematical obligations.
-/

namespace SixBirdsSAU.Framework.SignaturePresentation

open SignatureSyntax

universe u

variable {Sig : Signature}

inductive TypeIso (n : Nat) : Ty n → Ty n → Type where
  | refl (a : Ty n) : TypeIso n a a
  | symm : TypeIso n a b → TypeIso n b a
  | trans : TypeIso n a b → TypeIso n b c → TypeIso n a c
  | product : TypeIso n a b → TypeIso n c d → TypeIso n (.product a c) (.product b d)
  | arrow : TypeIso n a b → TypeIso n c d → TypeIso n (.arrow a c) (.arrow b d)
  | swap (a b : Ty n) : TypeIso n (.product a b) (.product b a)
  | associate (a b c : Ty n) : TypeIso n (.product (.product a b) c) (.product a (.product b c))
  | curry (a b c : Ty n) : TypeIso n (.arrow (.product a b) c) (.arrow a (.arrow b c))

def TypeIso.eval (I : Interpretation Sig) : TypeIso Sig.sortCount a b →
    a.denote I.carriers ≃ b.denote I.carriers
  | .refl _ => Equiv.refl _
  | .symm e => (e.eval I).symm
  | .trans e f => (e.eval I).trans (f.eval I)
  | .product e f => Equiv.prodCongr (e.eval I) (f.eval I)
  | .arrow e f => Equiv.arrowCongr (e.eval I) (f.eval I)
  | .swap _ _ => Equiv.prodComm _ _
  | .associate _ _ _ => Equiv.prodAssoc _ _ _
  | .curry _ _ _ => Equiv.curry _ _ _

/-- Isomorphism of the retained profiles for any declared finite signature.
The equation quantifies over all interpretations in the declared universe;
no preferred implementation can supply a presentation equivalence. -/
structure Iso (S T : SignatureSyntax.Profile Sig) where
  obligations : S.obligations = T.obligations
  structureMap : TypeIso Sig.sortCount S.expression.structureType T.expression.structureType
  expressionMap : TypeIso Sig.sortCount S.expression.expressionType T.expression.expressionType
  evaluates : ∀ (I : Interpretation.{u} Sig) x,
    T.expression.program.eval I (Environment.empty I) ((structureMap.eval I) x) =
      (expressionMap.eval I) (S.expression.program.eval I (Environment.empty I) x)

def Iso.refl (S : SignatureSyntax.Profile Sig) : Iso S S :=
  ⟨rfl, .refl _, .refl _, fun _ _ => rfl⟩

def Iso.symm {S T : SignatureSyntax.Profile Sig} (e : Iso S T) : Iso T S where
  obligations := e.obligations.symm
  structureMap := .symm e.structureMap
  expressionMap := .symm e.expressionMap
  evaluates := by
    intro I y
    have h := e.evaluates I ((e.structureMap.eval I).symm y)
    have h' : T.expression.program.eval I (Environment.empty I) y =
        (e.expressionMap.eval I) (S.expression.program.eval I (Environment.empty I)
          ((e.structureMap.eval I).symm y)) := by simpa using h
    exact ((Equiv.symm_apply_eq (e.expressionMap.eval I)).mpr h').symm

def Iso.trans {S T W : SignatureSyntax.Profile Sig} (e : Iso S T) (f : Iso T W) : Iso S W where
  obligations := e.obligations.trans f.obligations
  structureMap := .trans e.structureMap f.structureMap
  expressionMap := .trans e.expressionMap f.expressionMap
  evaluates := by
    intro I x
    change W.expression.program.eval I (Environment.empty I)
      ((f.structureMap.eval I) ((e.structureMap.eval I) x)) = _
    rw [f.evaluates, e.evaluates]
    rfl

def Equivalent (S T : SignatureSyntax.Profile Sig) : Prop := Nonempty (Iso.{u} S T)

theorem equivalent_refl (S : SignatureSyntax.Profile Sig) : Equivalent.{u} S S := ⟨Iso.refl S⟩

theorem equivalent_symm {S T : SignatureSyntax.Profile Sig} (h : Equivalent.{u} S T) :
    Equivalent.{u} T S := h.map Iso.symm

theorem equivalent_trans {S T W : SignatureSyntax.Profile Sig}
    (h : Equivalent.{u} S T) (k : Equivalent.{u} T W) : Equivalent.{u} S W := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  exact ⟨e.trans f⟩

/-- Re-present the same bridge, without changing its original answer type,
constructor, return relation, or mathematical obligations. -/
def Iso.transportRealization {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S T : SignatureSyntax.Profile Sig}
    (e : Iso S T) (R : Realization B S) : Realization B T where
  interpretation := R.interpretation
  structureEquiv := R.structureEquiv.trans (e.structureMap.eval R.interpretation)
  expressionEquiv := R.expressionEquiv.trans (e.expressionMap.eval R.interpretation)
  evaluates := by
    intro U
    change T.expression.program.eval R.interpretation (Environment.empty R.interpretation)
      ((e.structureMap.eval R.interpretation) (R.structureEquiv U)) = _
    rw [e.evaluates, R.evaluates]
    rfl

def Iso.transportCertificate {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S T : SignatureSyntax.Profile Sig}
    {U : B.Structure} {answer : Ans0 P p}
    (e : Iso S T) (C : CertifiedRealization B S U answer) : CertifiedRealization B T U answer where
  realization := e.transportRealization C.realization
  obligationSyntax := e.obligations.symm.trans C.obligationSyntax
  certificate := C.certificate

theorem transported_returns_iff {P : LowerProblemProfile} {p : P.Problem}
    {B : RepresentationContext P p} {S T : SignatureSyntax.Profile Sig}
    (e : Iso S T) (R : Realization B S) (U : B.Structure) (answer : Ans0 P p) :
    B.returns ((e.transportRealization R).decodedExpression U) answer ↔
      B.returns (R.decodedExpression U) answer := by
  rw [Realization.decoded_expression, Realization.decoded_expression]

/-- A genuine family typing map: each material has an interpretation and an
exact constructor equation on every promoted input, including invalid ones.
The original dependent lower problem, answer and six obligations are retained. -/
structure Family (T : ProfileTransfer.Schema) (S : SignatureSyntax.Profile Sig) where
  realizations : ∀ material, Realization.{u} (T.bridge material) S
  obligationSyntax : S.obligations = ProfileSyntax.representationSkeleton

def Family.instance {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (F : Family T S) (material : T.Material) : Instance S :=
  (F.realizations material).instance (T.promoted material)

def Family.erase {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (_F : Family T S) (_C : ProfileTransfer.RawInstance T) : SignatureSyntax.Profile Sig := S

def Family.submission {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (_F : Family T S) (C : ProfileTransfer.RawInstance T) :
    ProfileSyntax.Submission (ProfileSyntax.contextInterpretation (T.bridge C.material)
      (T.promoted C.material) (T.answer C.material)) :=
  ProfileSyntax.encodeSubmission _ _ _ C.submission

theorem family_presence_preserved {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (F : Family T S) (C : ProfileTransfer.RawInstance T) (field : CertificateField) :
    ((F.submission C).evidence field).isSome = (C.submission.evidence field).isSome :=
  ProfileSyntax.encoded_evidence_presence _ _ _ C.submission field

theorem family_validation_iff {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (F : Family T S) (C : ProfileTransfer.RawInstance T) :
    (F.submission C).Validated ↔ C.Validated :=
  ProfileSyntax.encoded_submission_validated_iff _ _ _ C.submission

def Family.certified {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (F : Family T S) (C : ProfileTransfer.CertifiedInstance T) :
    CertifiedRealization (T.bridge C.material) S (T.promoted C.material) (T.answer C.material) :=
  ⟨F.realizations C.material, F.obligationSyntax, C.certificate⟩

def Family.transport {T : ProfileTransfer.Schema} {S W : SignatureSyntax.Profile Sig}
    (F : Family T S) (e : Iso S W) : Family T W :=
  ⟨fun material => e.transportRealization (F.realizations material),
    e.obligations.symm.trans F.obligationSyntax⟩

theorem family_transport_presence {T : ProfileTransfer.Schema} {S W : SignatureSyntax.Profile Sig}
    (F : Family T S) (e : Iso S W) (C : ProfileTransfer.RawInstance T) (field : CertificateField) :
    (((F.transport e).submission C).evidence field).isSome =
      ((F.submission C).evidence field).isSome := rfl

theorem family_transport_validation {T : ProfileTransfer.Schema} {S W : SignatureSyntax.Profile Sig}
    (F : Family T S) (e : Iso S W) (C : ProfileTransfer.RawInstance T) :
    ((F.transport e).submission C).Validated ↔ (F.submission C).Validated := Iff.rfl

theorem family_formula_validation {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (F : Family T S) (C : ProfileTransfer.RawInstance T) (checked : C.Validated) :
    (⟨ProfileSyntax.contextInterpretation (T.bridge C.material) (T.promoted C.material)
      (T.answer C.material)⟩ : ProfileSyntax.Instance S.obligations).Validated := by
  rw [F.obligationSyntax]
  exact (ProfileSyntax.context_instance_validated_iff _ _ _).mpr
    (submitted_validated_implies_certificate _ _ _ C.submission checked)

theorem family_returns_iff {T : ProfileTransfer.Schema} {S : SignatureSyntax.Profile Sig}
    (F : Family T S) (material : T.Material) (U : (T.bridge material).Structure)
    (answer : Ans0 (T.profile material) (T.problem material)) :
    (T.bridge material).returns ((F.realizations material).decodedExpression U) answer ↔
      (T.bridge material).returns ((T.bridge material).expression U) answer :=
  (F.realizations material).returns_iff U answer

/-- A raw material package and its declared symbolic family typing. No
certificate is produced merely by constructing this package. -/
structure Candidate (Sig : Signature) where
  skeleton : SignatureSyntax.Profile Sig
  schema : ProfileTransfer.Schema
  typing : Family.{u} schema skeleton
  raw : ProfileTransfer.RawInstance schema

def Candidate.erase (C : Candidate Sig) : SignatureSyntax.Profile Sig := C.skeleton

def eraseCandidate (C : Candidate Sig) : ErasedProfile := ⟨Sig, C.erase⟩

def ProfileEquivalent (C D : Candidate.{u} Sig) : Prop := Equivalent.{u} C.erase D.erase

theorem profile_equivalent_refl (C : Candidate.{u} Sig) : ProfileEquivalent C C :=
  equivalent_refl _

theorem profile_equivalent_symm {C D : Candidate.{u} Sig} (h : ProfileEquivalent C D) :
    ProfileEquivalent D C := equivalent_symm h

theorem profile_equivalent_trans {C D E : Candidate.{u} Sig}
    (h : ProfileEquivalent C D) (k : ProfileEquivalent D E) : ProfileEquivalent C E :=
  equivalent_trans h k

def Candidate.represent (C : Candidate.{u} Sig) {S : SignatureSyntax.Profile Sig}
    (e : Iso C.skeleton S) : Candidate.{u} Sig :=
  ⟨S, C.schema, C.typing.transport e, C.raw⟩

theorem profile_equivalent_represent (C : Candidate.{u} Sig) {S : SignatureSyntax.Profile Sig}
    (e : Iso C.skeleton S) : ProfileEquivalent C (C.represent e) := ⟨e⟩

theorem represented_validation_iff (C : Candidate.{u} Sig) {S : SignatureSyntax.Profile Sig}
    (e : Iso C.skeleton S) : (C.represent e).raw.Validated ↔ C.raw.Validated := Iff.rfl

end SixBirdsSAU.Framework.SignaturePresentation
