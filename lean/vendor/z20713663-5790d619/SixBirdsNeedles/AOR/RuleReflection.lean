import SixBirdsNeedles.AOR.RuleClosure

/-! Nonthin reflection for rule presentations and audit ledgers. Base maps
transport facts and rule instances. Completion changes only the ledger, never
adding a witness or choosing its image. Equations compare entire morphisms. -/
namespace SixBirdsNeedles.AOR.RuleReflection

open SixBirdsNeedles.AOR.RuleClosure
universe u

structure Signature where
  Fact : Type u
  Rule : Type u
  rules : RuleSystem Fact Rule

structure SignatureMap (A B : Signature.{u}) where
  fact : A.Fact → B.Fact
  rule : A.Rule → B.Rule
  premises : ∀ r, B.rules.premises (rule r) = (A.rules.premises r).map fact
  conclusion : ∀ r, B.rules.conclusion (rule r) = fact (A.rules.conclusion r)

theorem SignatureMap.ext {A B : Signature.{u}} {f g : SignatureMap A B}
    (hf : f.fact = g.fact) (hr : f.rule = g.rule) : f = g := by
  cases f
  cases g
  cases hf
  cases hr
  rfl

def SignatureMap.identity (A : Signature.{u}) : SignatureMap A A where
  fact := id
  rule := id
  premises := by intro r; simp
  conclusion := by intro r; rfl

def SignatureMap.comp {A B C : Signature.{u}}
    (g : SignatureMap B C) (f : SignatureMap A B) : SignatureMap A C where
  fact := fun x => g.fact (f.fact x)
  rule := fun r => g.rule (f.rule r)
  premises := by
    intro r
    rw [g.premises, f.premises, List.map_map]
    rfl
  conclusion := by
    intro r
    rw [g.conclusion, f.conclusion]

/-- Rule transport proves inverse-image closure. -/
theorem pullback_closed {A B : Signature.{u}} (f : SignatureMap A B)
    {T : B.Fact → Prop} (hT : Closed B.rules T) :
    Closed A.rules (fun x => T (f.fact x)) := by
  intro r hPrem
  have h := hT (f.rule r) (by
    intro y hy
    rw [f.premises] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hPrem x hx)
  rw [f.conclusion] at h
  exact h

structure AuditObject where
  signature : Signature.{u}
  ledger : signature.Fact → Prop

structure Hom (A B : AuditObject.{u}) where
  base : SignatureMap A.signature B.signature
  preserves : ∀ x, A.ledger x → B.ledger (base.fact x)

theorem Hom.ext {A B : AuditObject.{u}} {f g : Hom A B}
    (h : f.base = g.base) : f = g := by
  cases f
  cases g
  cases h
  rfl

def identity (A : AuditObject.{u}) : Hom A A where
  base := SignatureMap.identity A.signature
  preserves := fun _ h => h

def comp {A B C : AuditObject.{u}} (g : Hom B C) (f : Hom A B) : Hom A C where
  base := g.base.comp f.base
  preserves := fun x hx => g.preserves _ (f.preserves x hx)

theorem comp_left_id {A B : AuditObject.{u}} (f : Hom A B) :
    comp (identity B) f = f := by
  apply Hom.ext
  apply SignatureMap.ext <;> rfl

theorem comp_right_id {A B : AuditObject.{u}} (f : Hom A B) :
    comp f (identity A) = f := by
  apply Hom.ext
  apply SignatureMap.ext <;> rfl

theorem comp_assoc {A B C D : AuditObject.{u}}
    (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp h (comp g f) = comp (comp h g) f := by
  apply Hom.ext
  rfl

def IsClosed (A : AuditObject.{u}) : Prop := Closed A.signature.rules A.ledger

def reflect (A : AuditObject.{u}) : AuditObject.{u} where
  signature := A.signature
  ledger := completion A.signature.rules A.ledger

theorem reflect_closed (A : AuditObject.{u}) : IsClosed (reflect A) :=
  completion_closed A.signature.rules A.ledger

def unit (A : AuditObject.{u}) : Hom A (reflect A) where
  base := SignatureMap.identity A.signature
  preserves := seed_le_completion A.signature.rules A.ledger

/-- Extension into a closed target requires no choice of new data. -/
def extend {A B : AuditObject.{u}} (hB : IsClosed B) (f : Hom A B) :
    Hom (reflect A) B where
  base := f.base
  preserves := fun _ hx =>
    hx (fun y => B.ledger (f.base.fact y)) f.preserves (pullback_closed f.base hB)

theorem extend_factors {A B : AuditObject.{u}} (hB : IsClosed B) (f : Hom A B) :
    comp (extend hB f) (unit A) = f := by
  apply Hom.ext
  apply SignatureMap.ext <;> rfl

theorem extend_unique {A B : AuditObject.{u}} (hB : IsClosed B) (f : Hom A B)
    (g : Hom (reflect A) B) (h : comp g (unit A) = f) : g = extend hB f := by
  apply Hom.ext
  have hb := congrArg Hom.base h
  change g.base.comp (SignatureMap.identity A.signature) = f.base at hb
  have hid : g.base.comp (SignatureMap.identity A.signature) = g.base := by
    cases g.base
    rfl
  rw [hid] at hb
  exact hb

/-- Existence and uniqueness in the nonthin hom type. -/
theorem reflection_universal {A B : AuditObject.{u}} (hB : IsClosed B) (f : Hom A B) :
    ∃ g : Hom (reflect A) B, comp g (unit A) = f ∧
      ∀ g' : Hom (reflect A) B, comp g' (unit A) = f → g' = g :=
  ⟨extend hB f, extend_factors hB f, fun g' h => extend_unique hB f g' h⟩

/-- All ambient arrows between closed objects are retained. -/
abbrev ClosedObject := {A : AuditObject.{u} // IsClosed A}
abbrev ClosedHom (A B : ClosedObject.{u}) := Hom A.val B.val

def map {A B : AuditObject.{u}} (f : Hom A B) : Hom (reflect A) (reflect B) :=
  extend (reflect_closed B) (comp (unit B) f)

theorem map_identity (A : AuditObject.{u}) : map (identity A) = identity (reflect A) := by
  apply Hom.ext
  rfl

theorem map_comp {A B C : AuditObject.{u}} (g : Hom B C) (f : Hom A B) :
    map (comp g f) = comp (map g) (map f) := by
  apply Hom.ext
  rfl

theorem unit_natural {A B : AuditObject.{u}} (f : Hom A B) :
    comp (map f) (unit A) = comp (unit B) f := by
  apply Hom.ext
  rfl

def counit {B : AuditObject.{u}} (hB : IsClosed B) : Hom (reflect B) B :=
  extend hB (identity B)

theorem counit_natural {A B : AuditObject.{u}} (hA : IsClosed A) (hB : IsClosed B)
    (f : Hom A B) : comp f (counit hA) = comp (counit hB) (map f) := by
  apply Hom.ext
  rfl

theorem triangle_left (A : AuditObject.{u}) :
    comp (counit (reflect_closed A)) (map (unit A)) = identity (reflect A) := by
  apply Hom.ext
  rfl

theorem triangle_right {B : AuditObject.{u}} (hB : IsClosed B) :
    comp (counit hB) (unit B) = identity B := extend_factors hB (identity B)

theorem extend_restrict {A B : AuditObject.{u}} (hB : IsClosed B)
    (g : Hom (reflect A) B) : extend hB (comp g (unit A)) = g := by
  exact (extend_unique hB (comp g (unit A)) g rfl).symm

theorem extend_precomp {A A' B : AuditObject.{u}} (hB : IsClosed B)
    (f : Hom A B) (k : Hom A' A) :
    extend hB (comp f k) = comp (extend hB f) (map k) := by
  apply Hom.ext
  rfl

theorem extend_postcomp {A B B' : AuditObject.{u}} (hB : IsClosed B) (hB' : IsClosed B')
    (f : Hom A B) (k : Hom B B') :
    extend hB' (comp k f) = comp k (extend hB f) := by
  apply Hom.ext
  rfl

def booleanObject : AuditObject where
  signature := {
    Fact := Bool
    Rule := Empty
    rules := {premises := Empty.elim, conclusion := Empty.elim}}
  ledger := fun _ => True

def booleanFlip : Hom booleanObject booleanObject where
  base := {
    fact := Bool.not
    rule := Empty.elim
    premises := fun r => Empty.elim r
    conclusion := fun r => Empty.elim r}
  preserves := fun _ _ => True.intro

theorem boolean_closed : IsClosed booleanObject := fun r => Empty.elim r

/-- A closed object has two different endomorphisms. -/
theorem nonthin : identity booleanObject ≠ booleanFlip := by
  intro h
  have hf := congrArg (fun f : Hom booleanObject booleanObject => f.base.fact false) h
  cases hf

end SixBirdsNeedles.AOR.RuleReflection
