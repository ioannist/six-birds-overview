import SixBirdsSAU.Framework.RepresentationLogic
import SixBirdsSAU.Framework.CaseProjection

/-!
A declared mathematical licensing relation. It checks the same six field
predicates and retains the actual lower-claim policy of the bridge. The useful
claim has an explicit instrument scope and an inference rule from accepted
fields. This is one concrete judgment semantics, not a theorem about every
unrestricted ClaimContext or arbitrary external reviewer.
-/
namespace SixBirdsSAU.Framework.InstrumentLicensing
open SixBirdsSAU.Framework

inductive MetaClaim where
  | field (target : CertificateField)
  | useful
  deriving DecidableEq, Repr

/-- Instrument permission is distinct from the mathematical truth of a field. -/
structure Policy where
  permits : MetaClaim → Prop

structure Ledger (Claim : Type u) where
  fields : List CertificateField
  lowerClaims : Claim → Prop

variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)

inductive Claim (LowerClaim : Type u) where
  | field (target : CertificateField)
  | useful
  | lower (content : LowerClaim)

/-- A field is accepted only if declared, permitted and actually true. -/
def fieldAccepted (Γ : Ledger B.Claim) (I : Policy) (target : CertificateField) : Prop :=
  target ∈ Γ.fields ∧ I.permits (.field target) ∧ B.FieldPasses U a target

/-- Useful is a derived claim; it also needs its own declared instrument scope. -/
def accepted (Γ : Ledger B.Claim) (I : Policy) : Claim B.Claim → Prop
  | .field target => fieldAccepted B U a Γ I target
  | .useful => I.permits .useful ∧ ∀ target, fieldAccepted B U a Γ I target
  | .lower content => Γ.lowerClaims content ∧ B.available content ∧ B.permitted content

/-- The theory parameter is the actual bridge context. A different context
cannot receive this judgment on the strength of the fixed bridge's witnesses. -/
def context : ClaimContext where
  Gamma := Ledger B.Claim
  Theory := RepresentationContext P p
  Instrument := Policy
  Claim := Claim B.Claim
  accepts Γ theory I claim := theory = B ∧ accepted B U a Γ I claim

def fieldsAccepted (Γ : Ledger B.Claim) (I : Policy) : Prop :=
  ∀ target, Claims (context B U a) Γ B I (.field target) PaperClaimStatus.accepted

theorem fields_accepted_truth (Γ : Ledger B.Claim) (I : Policy)
    (checked : fieldsAccepted B U a Γ I) : B.AllFieldsPass U a := by
  intro target
  exact (checked target).1.2.2.2

/-- The licensing step is derived from the judgment's explicit inference rule,
not from an independent hypothesis that the usefulness claim is already accepted. -/
theorem useful_accepted_iff (Γ : Ledger B.Claim) (I : Policy) :
    Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted ↔
      I.permits .useful ∧ fieldsAccepted B U a Γ I := by
  constructor
  · rintro ⟨⟨_, permitted, checked⟩, _⟩
    exact ⟨permitted, fun target => ⟨⟨rfl, checked target⟩, rfl⟩⟩
  · rintro ⟨permitted, checked⟩
    exact ⟨⟨rfl, permitted, fun target => (checked target).1.2⟩, rfl⟩

theorem licensed_soundness (Γ : Ledger B.Claim) (I : Policy)
    (licensed : Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted) :
    RepresentationSAU B U a ∧ ProfileSaturated P p ∧
      ProfileAcceptedAnswer P p a ∧ Strict B.oldView B.newView ∧
      (¬ B.lowerRepresentable U) ∧ B.AuditedReturn U a ∧ B.AuditPasses U a := by
  have allFields := fields_accepted_truth B U a Γ I ((useful_accepted_iff B U a Γ I).mp licensed).2
  exact ⟨(representation_iff_all_fields B U a).mpr allFields,
    allFields .saturation, allFields .resolution, allFields .strictness,
    allFields .nonDescent, allFields .descent, allFields .audit⟩

def declaredFields : List CertificateField :=
  [.saturation, .strictness, .nonDescent, .descent, .resolution, .audit]

theorem every_field_declared (target : CertificateField) : target ∈ declaredFields := by
  cases target <;> simp [declaredFields]

/-- This finite metadata policy registers all six fields and their useful conclusion. -/
def mathematicalPolicy : Policy := ⟨fun _ => True⟩

/-- The ledger uses the actual selected lower claims, not all possible claims. -/
def certificateLedger : Ledger B.Claim := ⟨declaredFields, B.claimed U a⟩

theorem certificate_fields_accepted (W : RepresentationProofPackage B U a) :
    fieldsAccepted B U a (certificateLedger B U a) mathematicalPolicy := by
  intro target
  exact ⟨⟨rfl, every_field_declared target, True.intro, (representation_iff_all_fields B U a).mp ⟨W⟩ target⟩, rfl⟩

theorem certificate_licensed (W : RepresentationProofPackage B U a) :
    Claims (context B U a) (certificateLedger B U a) B mathematicalPolicy
      .useful PaperClaimStatus.accepted :=
  (useful_accepted_iff B U a _ _).mpr ⟨True.intro, certificate_fields_accepted B U a W⟩

theorem selected_lower_claim_licensed (W : RepresentationProofPackage B U a)
    (content : B.Claim) (used : B.claimed U a content) :
    Claims (context B U a) (certificateLedger B U a) B mathematicalPolicy
      (.lower content) PaperClaimStatus.accepted :=
  ⟨⟨rfl, used, W.audit.2.2.1 content used, W.audit.2.2.2.2 content used⟩, rfl⟩

theorem false_lower_claim_rejected (Γ : Ledger B.Claim) (I : Policy)
    (content : B.Claim) (unavailable : ¬ B.available content) :
    ¬ Claims (context B U a) Γ B I (.lower content) PaperClaimStatus.accepted := by
  intro licensed
  exact unavailable licensed.1.2.2.1

theorem forbidden_lower_claim_rejected (Γ : Ledger B.Claim) (I : Policy)
    (content : B.Claim) (forbidden : ¬ B.permitted content) :
    ¬ Claims (context B U a) Γ B I (.lower content) PaperClaimStatus.accepted := by
  intro licensed
  exact forbidden licensed.1.2.2.2

/-- An actual failed mathematical check blocks the conclusion even when every
field is registered and the instrument permits Useful. -/
theorem failed_field_blocks (Γ : Ledger B.Claim) (I : Policy) (target : CertificateField)
    (failed : B.Failed U a target) :
    ¬ Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted := by
  intro licensed
  exact failed (fields_accepted_truth B U a Γ I
    ((useful_accepted_iff B U a Γ I).mp licensed).2 target)

/-- Dropping a checked mathematical field from the submitted ledger blocks
licensing even when a certificate exists elsewhere. -/
theorem undeclared_field_blocks (Γ : Ledger B.Claim) (I : Policy) (target : CertificateField)
    (missing : target ∉ Γ.fields) :
    ¬ Claims (context B U a) Γ B I .useful PaperClaimStatus.accepted := by
  intro licensed
  exact missing (((useful_accepted_iff B U a Γ I).mp licensed).2 target).1.2.1

theorem wrong_bridge_rejected (Γ : Ledger B.Claim) (I : Policy)
    (other : RepresentationContext P p) (different : other ≠ B) (claim : Claim B.Claim) :
    ¬ Claims (context B U a) Γ other I claim PaperClaimStatus.accepted := by
  intro licensed
  exact different licensed.1.1

/-- The same instrument admits each field, but places Useful outside its scope. -/
def fieldOnlyPolicy : Policy where
  permits
    | .field _ => True
    | .useful => False

/-- Countermodel to deriving arbitrary instrument acceptance from field truth
or even acceptance of all six fields alone. It changes a real permission. -/
theorem accepted_fields_do_not_force_useful (W : RepresentationProofPackage B U a) :
    fieldsAccepted B U a (certificateLedger B U a) fieldOnlyPolicy ∧
    ¬ Claims (context B U a) (certificateLedger B U a) B fieldOnlyPolicy
      .useful PaperClaimStatus.accepted := by
  constructor
  · intro target
    exact ⟨⟨rfl, every_field_declared target, True.intro, (representation_iff_all_fields B U a).mp ⟨W⟩ target⟩, rfl⟩
  · intro licensed
    exact ((useful_accepted_iff B U a _ _).mp licensed).1

/-- In the registered mathematical policy, scoped licensing is exactly the
same mathematical certificate, with the same bridge, structure and answer. -/
theorem mathematical_license_iff_certificate :
    Claims (context B U a) (certificateLedger B U a) B mathematicalPolicy
      .useful PaperClaimStatus.accepted ↔ RepresentationSAU B U a := by
  constructor
  · intro licensed
    exact (licensed_soundness B U a _ _ licensed).1
  · rintro ⟨W⟩
    exact certificate_licensed B U a W

/-- Shorthand for the specific registered mathematical judgment, preserving
its actual Gamma, bridge context and policy rather than quantifying over reviewers. -/
def MathematicalLicense : Prop :=
  Claims (context B U a) (certificateLedger B U a) B mathematicalPolicy
    .useful PaperClaimStatus.accepted

end SixBirdsSAU.Framework.InstrumentLicensing
