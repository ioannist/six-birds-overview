import SixBirdsNeedles.AOR.EvidenceColimit

/-! A construction-stable scope with FIXED external meanings. Each obligation
has a label in a fixed theory, and arrows preserve labels. Thus quotient
meanings are proved equivalent to the externally specified meanings; truth
cannot be weakened by choosing a new interpretation at the colimit. -/
namespace SixBirdsNeedles.AOR.ScopedEvidence

open SixBirdsNeedles.AOR
open EvidenceAudit
universe u

structure Theory where
  Label : Type u
  stratum : Label → DefectStrata.StratumName
  meaning : Label → Prop
  allowed : Label → Prop

structure Object (T : Theory.{u}) where
  base : EvidenceReflection.Object.{u}
  label : base.model.Obligation → T.Label
  stratum_eq : ∀ a, base.model.stratum a = T.stratum (label a)
  meaning_iff : ∀ a, base.model.meaning a ↔ T.meaning (label a)
  admissible : ∀ a, T.allowed (label a)

structure Hom {T : Theory.{u}} (A B : Object T) where
  base : EvidenceReflection.Hom A.base B.base
  label_eq : ∀ a, B.label (base.base.obligation a) = A.label a

theorem hom_ext {T : Theory.{u}} {A B : Object T} {f g : Hom A B}
    (h : f.base = g.base) : f = g := by
  cases f; cases g; cases h; rfl

def identity {T : Theory.{u}} (A : Object T) : Hom A A :=
  ⟨EvidenceReflection.identity A.base, fun _ => rfl⟩

def comp {T : Theory.{u}} {A B C : Object T} (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨EvidenceReflection.comp g.base f.base, fun a => (g.label_eq _).trans (f.label_eq a)⟩

theorem comp_left_id {T : Theory.{u}} {A B : Object T} (f : Hom A B) : comp (identity B) f = f :=
  hom_ext (EvidenceReflection.comp_left_id f.base)
theorem comp_right_id {T : Theory.{u}} {A B : Object T} (f : Hom A B) : comp f (identity A) = f :=
  hom_ext (EvidenceReflection.comp_right_id f.base)
theorem comp_assoc {T : Theory.{u}} {A B C D : Object T} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp h (comp g f) = comp (comp h g) f := hom_ext (EvidenceReflection.comp_assoc h.base g.base f.base)

/-- The model and labels are unchanged by completion. -/
def reflect {T : Theory.{u}} (A : Object T) : Object T :=
  { A with base := EvidenceReflection.reflect A.base }

def unit {T : Theory.{u}} (A : Object T) : Hom A (reflect A) :=
  ⟨EvidenceReflection.unit A.base, fun _ => rfl⟩

def extend {T : Theory.{u}} {A B : Object T} (hB : EvidenceReflection.IsClosed B.base)
    (f : Hom A B) : Hom (reflect A) B :=
  ⟨EvidenceReflection.extend hB f.base, f.label_eq⟩

theorem extend_factors {T : Theory.{u}} {A B : Object T} (hB : EvidenceReflection.IsClosed B.base)
    (f : Hom A B) : comp (extend hB f) (unit A) = f :=
  hom_ext (EvidenceReflection.extend_factors hB f.base)

theorem extend_unique {T : Theory.{u}} {A B : Object T} (hB : EvidenceReflection.IsClosed B.base)
    (f : Hom A B) (g : Hom (reflect A) B) (h : comp g (unit A) = f) : g = extend hB f :=
  hom_ext (EvidenceReflection.extend_unique hB f.base g.base (congrArg Hom.base h))

theorem reflection_universal {T : Theory.{u}} {A B : Object T}
    (hB : EvidenceReflection.IsClosed B.base) (f : Hom A B) :
    ∃ g : Hom (reflect A) B, comp g (unit A) = f ∧
      ∀ g' : Hom (reflect A) B, comp g' (unit A) = f → g' = g :=
  ⟨extend hB f, extend_factors hB f, fun g' h => extend_unique hB f g' h⟩

def map {T : Theory.{u}} {A B : Object T} (f : Hom A B) : Hom (reflect A) (reflect B) :=
  extend (EvidenceReflection.reflect_closed B.base) (comp (unit B) f)

theorem map_identity {T : Theory.{u}} (A : Object T) : map (identity A) = identity (reflect A) :=
  hom_ext (EvidenceReflection.map_identity A.base)

theorem map_comp {T : Theory.{u}} {A B C : Object T} (g : Hom B C) (f : Hom A B) :
    map (comp g f) = comp (map g) (map f) := hom_ext (EvidenceReflection.map_comp g.base f.base)

theorem unit_natural {T : Theory.{u}} {A B : Object T} (f : Hom A B) :
    comp (map f) (unit A) = comp (unit B) f := hom_ext (EvidenceReflection.unit_natural f.base)

def counit {T : Theory.{u}} {A : Object T} (hA : EvidenceReflection.IsClosed A.base) :
    Hom (reflect A) A := extend hA (identity A)

theorem counit_natural {T : Theory.{u}} {A B : Object T}
    (hA : EvidenceReflection.IsClosed A.base) (hB : EvidenceReflection.IsClosed B.base) (f : Hom A B) :
    comp f (counit hA) = comp (counit hB) (map f) :=
  hom_ext (EvidenceReflection.counit_natural hA hB f.base)

theorem triangle_left {T : Theory.{u}} (A : Object T) :
    comp (counit (EvidenceReflection.reflect_closed A.base)) (map (unit A)) = identity (reflect A) :=
  hom_ext (EvidenceReflection.triangle_left A.base)

theorem triangle_right {T : Theory.{u}} {A : Object T} (hA : EvidenceReflection.IsClosed A.base) :
    comp (counit hA) (unit A) = identity A := extend_factors hA (identity A)

/-- Both directions retain the external target even along a nonidentity map. -/
theorem faithful_meaning {T : Theory.{u}} {A B : Object T} (f : Hom A B) (a : A.base.model.Obligation) :
    B.base.model.meaning (f.base.base.obligation a) ↔ A.base.model.meaning a := by
  rw [B.meaning_iff, f.label_eq, ← A.meaning_iff]

structure Diagram (T : Theory.{u}) where
  Index : Type u
  Edge : Index → Index → Type u
  obj : Index → Object T
  arrow : ∀ {i j}, Edge i j → Hom (obj i) (obj j)

def erase {T : Theory.{u}} (D : Diagram T) : EvidenceColimit.Diagram.{u} where
  Index := D.Index
  Edge := D.Edge
  obj := fun i => (D.obj i).base
  arrow := fun e => (D.arrow e).base

structure Cocone {T : Theory.{u}} (D : Diagram T) where
  vertex : Object T
  leg : ∀ i, Hom (D.obj i) vertex
  commutes : ∀ {i j} (e : D.Edge i j), comp (leg j) (D.arrow e) = leg i

def eraseCocone {T : Theory.{u}} {D : Diagram T} (C : Cocone D) : EvidenceColimit.Cocone (erase D) where
  vertex := C.vertex.base
  leg := fun i => (C.leg i).base
  commutes := fun e => congrArg Hom.base (C.commutes e)

def quotientLabel {T : Theory.{u}} (D : Diagram T) : EvidenceColimit.OQ (erase D) → T.Label :=
  Quot.lift (fun a : EvidenceColimit.RawObligation (erase D) => (D.obj a.1).label a.2) (by
    intro a b h
    cases h with
    | edge e a => exact ((D.arrow e).label_eq a).symm)

/-- The existential-image interpretation returns exactly to the fixed theory. -/
theorem quotient_meaning_iff {T : Theory.{u}} (D : Diagram T) (a : EvidenceColimit.OQ (erase D)) :
    (EvidenceColimit.model (erase D)).meaning a ↔ T.meaning (quotientLabel D a) := by
  constructor
  · rintro ⟨i, b, rfl, hb⟩
    exact ((D.obj i).meaning_iff b).mp hb
  · refine Quot.inductionOn a ?_
    intro b hb
    exact ⟨b.1, b.2, rfl, ((D.obj b.1).meaning_iff b.2).mpr hb⟩

def vertex {T : Theory.{u}} (D : Diagram T) : Object T where
  base := EvidenceColimit.vertex (erase D)
  label := quotientLabel D
  stratum_eq := by
    intro a
    refine Quot.inductionOn a ?_
    intro b
    exact (D.obj b.1).stratum_eq b.2
  meaning_iff := quotient_meaning_iff D
  admissible := by
    intro a
    refine Quot.inductionOn a ?_
    intro b
    exact (D.obj b.1).admissible b.2

def leg {T : Theory.{u}} (D : Diagram T) (i : D.Index) : Hom (D.obj i) (vertex D) :=
  ⟨EvidenceColimit.leg (erase D) i, fun _ => rfl⟩

def cocone {T : Theory.{u}} (D : Diagram T) : Cocone D where
  vertex := vertex D
  leg := leg D
  commutes := fun e => hom_ext ((EvidenceColimit.cocone (erase D)).commutes e)

def descend {T : Theory.{u}} {D : Diagram T} (C : Cocone D) : Hom (vertex D) C.vertex where
  base := EvidenceColimit.descend (eraseCocone C)
  label_eq := by
    intro a
    refine Quot.inductionOn a ?_
    intro b
    exact (C.leg b.1).label_eq b.2

structure Colimit {T : Theory.{u}} (D : Diagram T) where
  cocone : Cocone D
  descend : ∀ C : Cocone D, Hom cocone.vertex C.vertex
  factors : ∀ (C : Cocone D) i, comp (descend C) (cocone.leg i) = C.leg i
  unique : ∀ (C : Cocone D) (f : Hom cocone.vertex C.vertex),
    (∀ i, comp f (cocone.leg i) = C.leg i) → f = descend C

/-- Admissibility and exact external meanings are retained by actual colimits. -/
def colimit {T : Theory.{u}} (D : Diagram T) : Colimit D where
  cocone := cocone D
  descend := descend
  factors := fun C i => hom_ext (EvidenceColimit.descend_factors (eraseCocone C) i)
  unique := fun C f h => hom_ext (EvidenceColimit.descend_unique (eraseCocone C) f.base
    (fun i => congrArg Hom.base (h i)))

def closedCocone {T : Theory.{u}} (D : Diagram T) : Cocone D where
  vertex := reflect (vertex D)
  leg := fun i => comp (unit (vertex D)) (leg D i)
  commutes := by
    intro i j e
    rw [← comp_assoc]
    exact congrArg (fun f => comp (unit (vertex D)) f) ((cocone D).commutes e)

structure ClosedColimit {T : Theory.{u}} (D : Diagram T) where
  cocone : Cocone D
  closed : EvidenceReflection.IsClosed cocone.vertex.base
  descend : ∀ C : Cocone D, EvidenceReflection.IsClosed C.vertex.base → Hom cocone.vertex C.vertex
  factors : ∀ (C : Cocone D) (h : EvidenceReflection.IsClosed C.vertex.base) i,
    comp (descend C h) (cocone.leg i) = C.leg i
  unique : ∀ (C : Cocone D) (h : EvidenceReflection.IsClosed C.vertex.base)
    (f : Hom cocone.vertex C.vertex), (∀ i, comp f (cocone.leg i) = C.leg i) → f = descend C h

def closedColimit {T : Theory.{u}} (D : Diagram T) : ClosedColimit D where
  cocone := closedCocone D
  closed := EvidenceReflection.reflect_closed (vertex D).base
  descend := fun C h => extend h (descend C)
  factors := by
    intro C h i
    change comp (extend h (descend C)) (comp (unit (vertex D)) (leg D i)) = C.leg i
    rw [comp_assoc, extend_factors]
    exact (colimit D).factors C i
  unique := by
    intro C h f hf
    apply extend_unique h (descend C) f
    apply (colimit D).unique C
    intro i
    rw [← comp_assoc]
    exact hf i

/-- A discharged quotient obligation establishes its ORIGINAL theory meaning. -/
theorem discharge_returns_to_theory {T : Theory.{u}} (D : Diagram T)
    (a : (vertex D).base.model.Obligation)
    (h : (reflect (vertex D)).base.ledger (.discharged a)) : T.meaning (quotientLabel D a) :=
  (quotient_meaning_iff D a).mp ((reflect (vertex D)).base.sound _ h)

theorem paid_colimit {T : Theory.{u}} (D : Diagram T)
    (hd : ∀ i a, (D.obj i).base.ledger (.declared a))
    (hp : ∀ i, FullyDischarged (D.obj i).base.model (D.obj i).base.ledger) :
    FullyDischarged (reflect (vertex D)).base.model (reflect (vertex D)).base.ledger :=
  EvidenceColimit.reflected_colimit_fullyDischarged (erase D) hd hp

abbrev budgetTheory : Theory where
  Label := Nat × Nat
  stratum := fun _ => .residual
  meaning := fun b => b.1 ≤ b.2
  allowed := fun b => b.1 ≤ b.2

abbrev duplicateBudgetModel : AuditModel where
  Obligation := Bool
  Evidence := Unit
  stratum := fun _ => .residual
  meaning := fun _ => 3 ≤ (7 : Nat)
  valid := fun _ _ => 3 + 4 = (7 : Nat)
  valid_sound := by intros; decide
  depends := fun _ _ => False

def duplicateBudgetObject : Object budgetTheory where
  base := ⟨duplicateBudgetModel, Interpreted duplicateBudgetModel, fun _ h => h⟩
  label := fun _ => (3, 7)
  stratum_eq := fun _ => rfl
  meaning_iff := fun _ => Iff.rfl
  admissible := by intro _; change 3 ≤ (7 : Nat); decide

def flipBudget : Hom duplicateBudgetObject duplicateBudgetObject where
  base := {
    base := {
      obligation := Bool.not
      evidence := id
      stratum_preserved := fun _ => rfl
      meaning_preserved := fun _ h => h
      valid_preserved := fun _ _ h => h
      depends_preserved := fun _ _ h => h }
    preserves := by intro x hx; cases x <;> exact hx }
  label_eq := fun _ => rfl

/-- Exact external meanings and admissibility do not force the category thin. -/
theorem nonthin : identity duplicateBudgetObject ≠ flipBudget := by
  intro h
  have he := congrArg (fun f : Hom duplicateBudgetObject duplicateBudgetObject =>
    f.base.base.obligation false) h
  change false = true at he
  cases he

end SixBirdsNeedles.AOR.ScopedEvidence
