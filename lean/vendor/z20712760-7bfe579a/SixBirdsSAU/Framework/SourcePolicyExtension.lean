import SixBirdsSAU.Framework.DeclaredInstrumentJudgment

/-! Extend the original source policy by an explicit additional requirement.
All other policies, the original context and the original scope remain fixed. -/
namespace SixBirdsSAU.Framework.SourcePolicyExtension
variable {P : LowerProblemProfile} {p : P.Problem}
variable (B : RepresentationContext P p) (U : B.Structure) (a : Ans0 P p)
variable (requirement : Prop) (I : DeclaredInstrumentJudgment.InstrumentFor B)

def withRequirement : DeclaredInstrumentJudgment.InstrumentFor B :=
  { I with sourcePolicy := fun claim => I.sourcePolicy claim ∧ requirement }

theorem other_policies_retained :
    (withRequirement B requirement I).vis = I.vis ∧
    (withRequirement B requirement I).theta = I.theta ∧
    (withRequirement B requirement I).bridgePolicy = I.bridgePolicy ∧
    (withRequirement B requirement I).auditPolicy = I.auditPolicy ∧
    (withRequirement B requirement I).nonclaimRegister = I.nonclaimRegister :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem checks_iff (Γ : DeclaredInstrumentJudgment.Scope B) (claim : InstrumentLicensing.Claim B.Claim) :
    (withRequirement B requirement I).Checks U Γ claim ↔ I.Checks U Γ claim ∧ requirement := by
  constructor
  · rintro ⟨visible, theta, bridge, audit, ⟨source, extra⟩, nonclaim⟩
    exact ⟨⟨visible, theta, bridge, audit, source, nonclaim⟩, extra⟩
  · rintro ⟨⟨visible, theta, bridge, audit, source, nonclaim⟩, extra⟩
    exact ⟨visible, theta, bridge, audit, ⟨source, extra⟩, nonclaim⟩

theorem useful_accepted_iff (Γ : DeclaredInstrumentJudgment.Scope B) :
    Claims (DeclaredInstrumentJudgment.context B U a) Γ B (withRequirement B requirement I)
      .useful PaperClaimStatus.accepted ↔
      Claims (DeclaredInstrumentJudgment.context B U a) Γ B I .useful PaperClaimStatus.accepted ∧ requirement := by
  constructor
  · intro accepted
    obtain ⟨conclusion, extra⟩ := (checks_iff B U requirement I Γ .useful).mp accepted.1.2.2
    refine ⟨⟨⟨rfl, ?_, conclusion⟩, rfl⟩, extra⟩
    intro field
    obtain ⟨recorded, truth, checked⟩ := accepted.1.2.1 field
    exact ⟨recorded, truth, ((checks_iff B U requirement I Γ (.field field)).mp checked).1⟩
  · rintro ⟨accepted, extra⟩
    refine ⟨⟨rfl, ?_, (checks_iff B U requirement I Γ .useful).mpr ⟨accepted.1.2.2, extra⟩⟩, rfl⟩
    intro field
    obtain ⟨recorded, truth, checked⟩ := accepted.1.2.1 field
    exact ⟨recorded, truth, (checks_iff B U requirement I Γ (.field field)).mpr ⟨checked, extra⟩⟩
end SixBirdsSAU.Framework.SourcePolicyExtension
