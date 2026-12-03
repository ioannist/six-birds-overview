import SixBirdsNeedles.AOR.EvidenceAudit

/-! Reflection inside the category of sound evidence ledgers and semantic
model maps. Full semantic discharge is a further result on evidence-ready
seeds, characterized in EvidenceAudit; it is not promised for every seed. -/
namespace SixBirdsNeedles.AOR.EvidenceReflection

open SixBirdsNeedles.AOR.RuleClosure
open SixBirdsNeedles.AOR.EvidenceAudit
universe u

def modelIdentity (M : AuditModel.{u}) : ModelMap M M where
  obligation := id
  evidence := id
  stratum_preserved := fun _ => rfl
  meaning_preserved := fun _ h => h
  valid_preserved := fun _ _ h => h
  depends_preserved := fun _ _ h => h

def modelComp {M N P : AuditModel.{u}} (g : ModelMap N P) (f : ModelMap M N) : ModelMap M P where
  obligation := fun o => g.obligation (f.obligation o)
  evidence := fun e => g.evidence (f.evidence e)
  stratum_preserved := fun o => (g.stratum_preserved _).trans (f.stratum_preserved o)
  meaning_preserved := fun o h => g.meaning_preserved _ (f.meaning_preserved o h)
  valid_preserved := fun e o h => g.valid_preserved _ _ (f.valid_preserved e o h)
  depends_preserved := fun o d h => g.depends_preserved _ _ (f.depends_preserved o d h)

theorem model_ext {M N : AuditModel.{u}} {f g : ModelMap M N}
    (ho : f.obligation = g.obligation) (he : f.evidence = g.evidence) : f = g := by
  cases f
  cases g
  cases ho
  cases he
  rfl

structure Object where
  model : AuditModel.{u}
  ledger : Fact model → Prop
  sound : Below ledger (Interpreted model)

structure Hom (A B : Object.{u}) where
  base : ModelMap A.model B.model
  preserves : ∀ x, A.ledger x → B.ledger (base.fact x)

theorem hom_ext {A B : Object.{u}} {f g : Hom A B} (h : f.base = g.base) : f = g := by
  cases f
  cases g
  cases h
  rfl

def identity (A : Object.{u}) : Hom A A where
  base := modelIdentity A.model
  preserves := by intro x hx; cases x <;> exact hx

def comp {A B C : Object.{u}} (g : Hom B C) (f : Hom A B) : Hom A C where
  base := modelComp g.base f.base
  preserves := by
    intro x hx
    have h := g.preserves _ (f.preserves _ hx)
    cases x <;> exact h

theorem comp_left_id {A B : Object.{u}} (f : Hom A B) : comp (identity B) f = f := by
  apply hom_ext
  apply model_ext <;> rfl

theorem comp_right_id {A B : Object.{u}} (f : Hom A B) : comp f (identity A) = f := by
  apply hom_ext
  apply model_ext <;> rfl

theorem comp_assoc {A B C D : Object.{u}} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp h (comp g f) = comp (comp h g) f := by
  apply hom_ext
  apply model_ext <;> rfl

def IsClosed (A : Object.{u}) := Closed (rules A.model) A.ledger

def reflect (A : Object.{u}) : Object.{u} where
  model := A.model
  ledger := completion (rules A.model) A.ledger
  sound := completion_semantic_sound A.model A.ledger A.sound

theorem reflect_closed (A : Object.{u}) : IsClosed (reflect A) :=
  completion_closed (rules A.model) A.ledger

def unit (A : Object.{u}) : Hom A (reflect A) where
  base := modelIdentity A.model
  preserves := by
    intro x hx
    have h := seed_le_completion (rules A.model) A.ledger x hx
    cases x <;> exact h

def extend {A B : Object.{u}} (hB : IsClosed B) (f : Hom A B) : Hom (reflect A) B where
  base := f.base
  preserves := fun _ hx => hx (fun y => B.ledger (f.base.fact y)) f.preserves
    (SixBirdsNeedles.AOR.RuleReflection.pullback_closed f.base.signatureMap hB)

theorem extend_factors {A B : Object.{u}} (hB : IsClosed B) (f : Hom A B) :
    comp (extend hB f) (unit A) = f := by
  apply hom_ext
  apply model_ext <;> rfl

theorem extend_unique {A B : Object.{u}} (hB : IsClosed B) (f : Hom A B)
    (g : Hom (reflect A) B) (h : comp g (unit A) = f) : g = extend hB f := by
  apply hom_ext
  apply model_ext
  · exact congrArg (fun k => k.base.obligation) h
  · exact congrArg (fun k => k.base.evidence) h

/-- Full reflection for sound ledgers, with actual semantic model maps. -/
theorem reflection_universal {A B : Object.{u}} (hB : IsClosed B) (f : Hom A B) :
    ∃ g : Hom (reflect A) B, comp g (unit A) = f ∧
      ∀ g' : Hom (reflect A) B, comp g' (unit A) = f → g' = g :=
  ⟨extend hB f, extend_factors hB f, fun g' h => extend_unique hB f g' h⟩

def map {A B : Object.{u}} (f : Hom A B) : Hom (reflect A) (reflect B) :=
  extend (reflect_closed B) (comp (unit B) f)

theorem map_identity (A : Object.{u}) : map (identity A) = identity (reflect A) := by
  apply hom_ext
  apply model_ext <;> rfl

theorem map_comp {A B C : Object.{u}} (g : Hom B C) (f : Hom A B) :
    map (comp g f) = comp (map g) (map f) := by
  apply hom_ext
  apply model_ext <;> rfl

theorem unit_natural {A B : Object.{u}} (f : Hom A B) :
    comp (map f) (unit A) = comp (unit B) f := by
  apply hom_ext
  apply model_ext <;> rfl

def counit {B : Object.{u}} (hB : IsClosed B) : Hom (reflect B) B := extend hB (identity B)

theorem counit_natural {A B : Object.{u}} (hA : IsClosed A) (hB : IsClosed B) (f : Hom A B) :
    comp f (counit hA) = comp (counit hB) (map f) := by
  apply hom_ext
  apply model_ext <;> rfl

theorem triangle_left (A : Object.{u}) :
    comp (counit (reflect_closed A)) (map (unit A)) = identity (reflect A) := by
  apply hom_ext
  apply model_ext <;> rfl

theorem triangle_right {B : Object.{u}} (hB : IsClosed B) :
    comp (counit hB) (unit B) = identity B := extend_factors hB (identity B)

/-- Readiness is exactly the additional evidence needed for full discharge. -/
theorem ready_landing (A : Object.{u}) (h : EvidenceReady A.model A.ledger) :
    IsClosed (reflect A) ∧ FullyDischarged A.model (reflect A).ledger :=
  ⟨reflect_closed A, (completion_fullyDischarged_iff A.model A.ledger).mpr h⟩

theorem readiness_preserved (A : Object.{u}) (h : EvidenceReady A.model A.ledger) :
    EvidenceReady (reflect A).model (reflect A).ledger := by
  apply (completion_fullyDischarged_iff A.model (completion (rules A.model) A.ledger)).mp
  rw [completion_idempotent]
  exact (ready_landing A h).2

/-- Rule-fixed points coincide with the four actual ledger closure conditions. -/
theorem fixed_point_characterization (A : Object.{u}) :
    IsClosed A ↔ LedgerClosed A.model A.ledger := closed_iff_ledger_closed A.model A.ledger

/-- A sound, closed ledger with substantive inequality semantics. -/
def budgetObject : Object where
  model := scalarBudgetModel
  ledger := Interpreted scalarBudgetModel
  sound := fun _ h => h

def doubleBudgetHom : Hom budgetObject budgetObject where
  base := doubleBudgets
  preserves := doubleBudgets.interpretation_preserved

theorem budgetObject_closed : IsClosed budgetObject := rules_sound scalarBudgetModel

/-- Nonthinness survives the sound semantic restriction. -/
theorem semantic_nonthin : identity budgetObject ≠ doubleBudgetHom := by
  intro h
  have he := congrArg (fun f : Hom budgetObject budgetObject => (f.base.obligation (1, 2)).1) h
  change 1 = 2 at he
  omega

end SixBirdsNeedles.AOR.EvidenceReflection
