import SixBirdsSAU.Framework.ProfileSyntax
import SixBirdsSAU.Framework.CaseProjection
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Image

/-!
General instantiation rules on actual profiles, selected expressions and answers.
The declared pattern contributes the non-descent and return facts; the other
same-instance conditions remain explicit. These rules make no inference about
arbitrary external recognition, active roles, or classification by a name.
-/

namespace SixBirdsSAU.Framework.ProfileInstantiation

variable {P : LowerProblemProfile} {p : P.Problem}

def rootCertificate (B : UpdateContext P p) (U : B.State → B.State) (n : Nat)
    (answer : Ans0 P p) (selected : B.expression U = U^[n])
    (saturation : ProfileSaturated P p) (strictness : Strict B.shadow B.promotedView)
    (hidden : B.NonDesc U)
    (powerReturn : ∀ x, B.shadow (U^[n] x) = B.lowerReturn answer (B.shadow x))
    (resolution : ProfileAcceptedAnswer P p answer) (audit : B.AuditPasses U answer) :
    ProofPackage B U answer where
  saturation := saturation
  strictness := strictness
  nonDescent := hidden
  auditedDescent := ⟨by
    intro x
    rw [selected]
    exact powerReturn x, resolution, audit⟩
  resolution := resolution
  audit := audit

/-- The source root lemma is valid for any iterate once the actual return is
proved. Its degree restriction is unnecessary for certificate assembly. -/
theorem root_composite_instantiation (B : UpdateContext P p) (U : B.State → B.State)
    (n : Nat) (answer : Ans0 P p) (selected : B.expression U = U^[n])
    (saturation : ProfileSaturated P p) (strictness : Strict B.shadow B.promotedView)
    (hidden : B.NonDesc U)
    (powerReturn : ∀ x, B.shadow (U^[n] x) = B.lowerReturn answer (B.shadow x))
    (resolution : ProfileAcceptedAnswer P p answer) (audit : B.AuditPasses U answer) :
    SAU B U answer ∧ B.expression U = U^[n] ∧
    ProfileSyntax.Validated (ProfileSyntax.contextInterpretation (updateRepresentation B) U answer) := by
  let W := rootCertificate B U n answer selected saturation strictness hidden powerReturn resolution audit
  exact ⟨⟨W⟩, selected, ProfileSyntax.certificate_validates_syntax _ _ _
    (updateRepresentationCertificate W)⟩

def coefficientCertificate (B : RepresentationContext P p) {Raw : Type u}
    (formed : B.Structure → Raw) (extract : B.Structure → Raw → B.Expression)
    (eta : B.Structure) (answer : Ans0 P p)
    (selected : B.expression eta = extract eta (formed eta))
    (saturation : ProfileSaturated P p) (strictness : Strict B.oldView B.newView)
    (hidden : ¬ B.lowerRepresentable eta)
    (extractedReturn : B.returns (extract eta (formed eta)) answer)
    (resolution : ProfileAcceptedAnswer P p answer) (audit : B.AuditPasses eta answer) :
    RepresentationProofPackage B eta answer where
  saturation := saturation
  strictness := strictness
  nonDescent := hidden
  auditedDescent := ⟨selected.symm ▸ extractedReturn, resolution, audit⟩
  resolution := resolution
  audit := audit

/-- A declared coefficient/standard-part audit can depend on its direction.
No algebra, polynomial, scalar field or special primitive is imposed here. -/
theorem coefficient_instantiation (B : RepresentationContext P p) {Raw : Type u}
    (formed : B.Structure → Raw) (extract : B.Structure → Raw → B.Expression)
    (eta : B.Structure) (answer : Ans0 P p)
    (selected : B.expression eta = extract eta (formed eta))
    (saturation : ProfileSaturated P p) (strictness : Strict B.oldView B.newView)
    (hidden : ¬ B.lowerRepresentable eta)
    (extractedReturn : B.returns (extract eta (formed eta)) answer)
    (resolution : ProfileAcceptedAnswer P p answer) (audit : B.AuditPasses eta answer) :
    RepresentationSAU B eta answer ∧ B.expression eta = extract eta (formed eta) ∧
    ProfileSyntax.Validated (ProfileSyntax.contextInterpretation B eta answer) := by
  let W := coefficientCertificate B formed extract eta answer selected
    saturation strictness hidden extractedReturn resolution audit
  exact ⟨⟨W⟩, selected, ProfileSyntax.certificate_validates_syntax _ _ _ W⟩

/-- A material fixed-field channel. The range equality, target answer and return
rule are all stated on actual elements. This is not an erased syntax record. -/
structure InvariantChannel (B : RepresentationContext P p) where
  Base : Type u
  Symmetry : Type v
  embed : Base → B.Structure
  embed_injective : Function.Injective embed
  action : Symmetry → B.Structure → B.Structure
  value : B.Expression → B.Structure
  fixedField : ∀ x, (∀ g, action g x = x) ↔ x ∈ Set.range embed
  lowerRepresentation : ∀ U, B.lowerRepresentable U ↔ U ∈ Set.range embed
  read : Base → Ans0 P p
  returns : ∀ expression b, embed b = value expression → B.returns expression (read b)

noncomputable def InvariantChannel.descendant {B : RepresentationContext P p}
    (C : InvariantChannel B) (U : B.Structure)
    (fixed : ∀ g, C.action g (C.value (B.expression U)) = C.value (B.expression U)) : C.Base :=
  Classical.choose ((C.fixedField _).mp fixed)

theorem InvariantChannel.descendant_equation {B : RepresentationContext P p}
    (C : InvariantChannel B) (U : B.Structure)
    (fixed : ∀ g, C.action g (C.value (B.expression U)) = C.value (B.expression U)) :
    C.embed (C.descendant U fixed) = C.value (B.expression U) :=
  Classical.choose_spec ((C.fixedField _).mp fixed)

theorem InvariantChannel.descendant_unique {B : RepresentationContext P p}
    (C : InvariantChannel B) (U : B.Structure)
    (fixed : ∀ g, C.action g (C.value (B.expression U)) = C.value (B.expression U))
    (b : C.Base) (equation : C.embed b = C.value (B.expression U)) :
    b = C.descendant U fixed := by
  exact C.embed_injective (equation.trans (C.descendant_equation U fixed).symm)

noncomputable def invariantCertificate (B : RepresentationContext P p)
    (C : InvariantChannel B) (U : B.Structure)
    (fixed : ∀ g, C.action g (C.value (B.expression U)) = C.value (B.expression U))
    (saturation : ProfileSaturated P p) (strictness : Strict B.oldView B.newView)
    (hidden : U ∉ Set.range C.embed)
    (resolution : ProfileAcceptedAnswer P p (C.read (C.descendant U fixed)))
    (audit : B.AuditPasses U (C.read (C.descendant U fixed))) :
    RepresentationProofPackage B U (C.read (C.descendant U fixed)) where
  saturation := saturation
  strictness := strictness
  nonDescent := fun h => hidden ((C.lowerRepresentation U).mp h)
  auditedDescent := ⟨C.returns _ _ (C.descendant_equation U fixed), resolution, audit⟩
  resolution := resolution
  audit := audit

/-- The base representative is constructed from fixed-field equality; its
acceptance and audit refer to that same readout of that same selected input. -/
theorem invariant_instantiation (B : RepresentationContext P p)
    (C : InvariantChannel B) (U : B.Structure)
    (fixed : ∀ g, C.action g (C.value (B.expression U)) = C.value (B.expression U))
    (saturation : ProfileSaturated P p) (strictness : Strict B.oldView B.newView)
    (hidden : U ∉ Set.range C.embed)
    (resolution : ProfileAcceptedAnswer P p (C.read (C.descendant U fixed)))
    (audit : B.AuditPasses U (C.read (C.descendant U fixed))) :
    (∃! b, C.embed b = C.value (B.expression U)) ∧
    RepresentationSAU B U (C.read (C.descendant U fixed)) ∧
    ProfileSyntax.Validated (ProfileSyntax.contextInterpretation B U
      (C.read (C.descendant U fixed))) := by
  let W := invariantCertificate B C U fixed saturation strictness hidden resolution audit
  exact ⟨⟨C.descendant U fixed, C.descendant_equation U fixed,
    fun b equation => C.descendant_unique U fixed b equation⟩,
    ⟨W⟩, ProfileSyntax.certificate_validates_syntax _ _ _ W⟩

/-- A selected obstruction channel ties exactness to passing candidates for the
original problem. Saturation can then prove non-descent at this actual input. -/
structure ObstructionCriterion (B : RepresentationContext P p) where
  Ledger : Type u
  zero : Ledger
  classOf : B.Structure → Ledger
  exactIff : ∀ U, classOf U = zero ↔ B.lowerRepresentable U
  candidateSound : ∀ U, B.admissible U → B.lowerRepresentable U →
    ∃ candidate : Cand0 P p, CandidatePasses P p candidate

theorem saturation_forces_nonzero (B : RepresentationContext P p) (C : ObstructionCriterion B)
    (U : B.Structure) (saturation : ProfileSaturated P p) (admissible : B.admissible U) :
    C.classOf U ≠ C.zero ∧ ¬ B.lowerRepresentable U := by
  have hidden : ¬ B.lowerRepresentable U := by
    intro representable
    obtain ⟨candidate, passing⟩ := C.candidateSound U admissible representable
    exact saturation candidate passing
  exact ⟨fun zero => hidden ((C.exactIff U).mp zero), hidden⟩

end SixBirdsSAU.Framework.ProfileInstantiation
