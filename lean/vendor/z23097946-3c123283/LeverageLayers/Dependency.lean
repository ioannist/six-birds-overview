import LeverageLayers.Certificate
namespace LeverageLayers
universe u
/-- L1-D4: the four declared component dependency sets. -/
structure Dependencies (Lab : Type u) where
  construction : Set Lab
  applicability : Set Lab
  law : Set Lab
  returns : Set Lab

def ForbiddenFree {Lab : Type u} (Forb dep : Set Lab) : Prop := Disjoint dep Forb

def Dependencies.OracleFree {Lab : Type u} (Forb : Set Lab) (d : Dependencies Lab) : Prop :=
  ForbiddenFree Forb d.construction ∧ ForbiddenFree Forb d.applicability ∧
    ForbiddenFree Forb d.law ∧ ForbiddenFree Forb d.returns

def SoundMove {Lab : Type u} {ι : Type} (premises output : Set Lab)
    (inputs : ι → Set Lab) : Prop := output ⊆ premises ∪ ⋃ i, inputs i

/-- L1-T5 for an arbitrary family of inputs. -/
theorem sound_move_preserves {Lab : Type u} {ι : Type} {Forb premises output : Set Lab}
    {inputs : ι → Set Lab} (h : SoundMove premises output inputs)
    (hp : ForbiddenFree Forb premises) (hi : ∀ i, ForbiddenFree Forb (inputs i)) :
    ForbiddenFree Forb output := by
  apply Set.disjoint_left.mpr
  intro l ho hf
  rcases h ho with hl | hl
  · exact Set.disjoint_left.mp hp hl hf
  · obtain ⟨i, hl⟩ := Set.mem_iUnion.mp hl
    exact Set.disjoint_left.mp (hi i) hl hf

/-- Derivation trees retain each soundness bound and declared premise set. -/
inductive AuditedDerivation {Lab : Type u} (Forb : Set Lab) : Set Lab → Prop where
  | input {d} : ForbiddenFree Forb d → AuditedDerivation Forb d
  | move {ι : Type} {d p} {inputs : ι → Set Lab} : SoundMove p d inputs →
      ForbiddenFree Forb p → (∀ i, AuditedDerivation Forb (inputs i)) → AuditedDerivation Forb d

theorem derivation_preserves {Lab : Type u} {Forb d : Set Lab}
    (h : AuditedDerivation Forb d) : ForbiddenFree Forb d := by
  induction h with
  | input hf => exact hf
  | move hs hp _ ih => exact sound_move_preserves hs hp ih

def Dependencies.sequential {Lab : Type u} (d₁ d₂ : Dependencies Lab) (bridge : Set Lab) :
    Dependencies Lab where
  construction := d₂.construction
  applicability := d₁.construction ∪ d₁.applicability ∪ d₁.law ∪ d₁.returns ∪ bridge
  law := d₂.law
  returns := d₂.returns

def Dependencies.conjunctive {Lab : Type u} (d₁ d₂ : Dependencies Lab) : Dependencies Lab where
  construction := d₁.construction ∪ d₂.construction
  applicability := d₁.applicability ∪ d₂.applicability
  law := d₁.law ∪ d₂.law
  returns := d₁.returns ∪ d₂.returns

theorem sequential_oracleFree {Lab : Type u} {Forb : Set Lab} {d₁ d₂ : Dependencies Lab}
    {bridge : Set Lab} (h₁ : d₁.OracleFree Forb) (h₂ : d₂.OracleFree Forb)
    (hb : ForbiddenFree Forb bridge) : (d₁.sequential d₂ bridge).OracleFree Forb := by
  rcases h₁ with ⟨he, ha, hl, hr⟩
  refine ⟨h₂.1, ?_, h₂.2.2.1, h₂.2.2.2⟩
  simpa [ForbiddenFree, Dependencies.sequential, Set.disjoint_union_left] using
    (And.intro (And.intro (And.intro (And.intro he ha) hl) hr) hb)

theorem conjunctive_oracleFree {Lab : Type u} {Forb : Set Lab} {d₁ d₂ : Dependencies Lab}
    (h₁ : d₁.OracleFree Forb) (h₂ : d₂.OracleFree Forb) : (d₁.conjunctive d₂).OracleFree Forb := by
  simpa [Dependencies.OracleFree, ForbiddenFree, Dependencies.conjunctive,
    Set.disjoint_union_left] using
    And.intro (And.intro h₁.1 h₂.1) (And.intro (And.intro h₁.2.1 h₂.2.1)
      (And.intro (And.intro h₁.2.2.1 h₂.2.2.1) (And.intro h₁.2.2.2 h₂.2.2.2)))

/-- A declared proposition bundle, its labels, and the actual derivation of the law. -/
structure DeclaredLaw (A : Type) (H G : A → Prop) (Lab : Type u) where
  premise : Prop
  labels : Set Lab
  holds : premise
  derive : premise → ∀ a, H a → G a

def DeclaredLaw.proof {A : Type} {H G : A → Prop} {Lab : Type u}
    (d : DeclaredLaw A H G Lab) : ∀ a, H a → G a := d.derive d.holds

/-- L1-D10: the stored law is derived from a proved, labelled premise bundle. -/
structure LeverageCertificate {X : Type} (tr : Translation X) (S : X → Prop)
    (Lab : Type u) (Forb : Set Lab) where
  certificate : ClosureCertificate tr S
  dependencies : Dependencies Lab
  oracleFree : dependencies.OracleFree Forb
  declaredLaw : DeclaredLaw certificate.A certificate.H certificate.G Lab
  lawDerived : certificate.law = declaredLaw.proof
  lawAccounted : declaredLaw.labels ⊆ dependencies.law

theorem LeverageCertificate.premises_oracleFree {X : Type} {tr : Translation X}
    {S : X → Prop} {Lab : Type u} {Forb : Set Lab}
    (c : LeverageCertificate tr S Lab Forb) : ForbiddenFree Forb c.declaredLaw.labels :=
  Set.disjoint_left.mpr (fun _ hl hf =>
    Set.disjoint_left.mp c.oracleFree.2.2.1 (c.lawAccounted hl) hf)

inductive FailureKind where
  | logicalCounterexample
  | methodologicalFailure

/-- Typed obstructions: logical failures and the three methodological failures. -/
inductive ObstructionKind where
  | counterexample
  | circular
  | unsupported
  | insufficient
  deriving DecidableEq

def ObstructionKind.kind : ObstructionKind → FailureKind
  | .counterexample => .logicalCounterexample
  | .circular | .unsupported | .insufficient => .methodologicalFailure
/-- L1-D11 is descriptive data, not a strengthened soundness claim. -/
structure FailureSignature where
  premises : Prop
  attemptedConclusion : Prop
  obstruction : ObstructionKind
  premisesHold : premises
  obstructionWitness : Prop
  witness : obstructionWitness
  refutes : obstruction = .counterexample → ¬attemptedConclusion

def FailureSignature.kind (s : FailureSignature) : FailureKind := s.obstruction.kind
end LeverageLayers
