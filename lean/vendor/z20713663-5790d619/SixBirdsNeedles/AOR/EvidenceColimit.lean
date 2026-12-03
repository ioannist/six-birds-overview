import SixBirdsNeedles.AOR.EvidenceReflection

/-! Small colimits of sound semantic ledgers. Meanings in the quotient are
existential images of stage meanings. This is appropriate for the declared
forward-implication model maps; it does not assert preservation of an externally
fixed physical interpretation or of an arbitrary admissibility scope. -/
namespace SixBirdsNeedles.AOR.EvidenceColimit

open SixBirdsNeedles.AOR.EvidenceAudit
open SixBirdsNeedles.AOR.EvidenceReflection
universe u

structure Diagram where
  Index : Type u
  Edge : Index → Index → Type u
  obj : Index → Object.{u}
  arrow : ∀ {i j}, Edge i j → Hom (obj i) (obj j)

structure Cocone (D : Diagram.{u}) where
  vertex : Object.{u}
  leg : ∀ i, Hom (D.obj i) vertex
  commutes : ∀ {i j} (e : D.Edge i j), comp (leg j) (D.arrow e) = leg i

abbrev RawObligation (D : Diagram.{u}) := (i : D.Index) × (D.obj i).model.Obligation
abbrev RawEvidence (D : Diagram.{u}) := (i : D.Index) × (D.obj i).model.Evidence

inductive ObligationRel (D : Diagram.{u}) : RawObligation D → RawObligation D → Prop where
  | edge {i j} (e : D.Edge i j) (a : (D.obj i).model.Obligation) :
      ObligationRel D ⟨i, a⟩ ⟨j, (D.arrow e).base.obligation a⟩

inductive EvidenceRel (D : Diagram.{u}) : RawEvidence D → RawEvidence D → Prop where
  | edge {i j} (e : D.Edge i j) (a : (D.obj i).model.Evidence) :
      EvidenceRel D ⟨i, a⟩ ⟨j, (D.arrow e).base.evidence a⟩

abbrev OQ (D : Diagram.{u}) := Quot (ObligationRel D)
abbrev EQ (D : Diagram.{u}) := Quot (EvidenceRel D)
def oi (D : Diagram.{u}) (i : D.Index) (a : (D.obj i).model.Obligation) : OQ D :=
  Quot.mk _ ⟨i, a⟩
def ei (D : Diagram.{u}) (i : D.Index) (a : (D.obj i).model.Evidence) : EQ D :=
  Quot.mk _ ⟨i, a⟩

def stratum (D : Diagram.{u}) : OQ D → SixBirdsNeedles.AOR.DefectStrata.StratumName :=
  Quot.lift (fun a : RawObligation D => (D.obj a.1).model.stratum a.2) (by
    intro a b h
    cases h with
    | edge e a => exact ((D.arrow e).base.stratum_preserved a).symm)

def model (D : Diagram.{u}) : AuditModel.{u} where
  Obligation := OQ D
  Evidence := EQ D
  stratum := stratum D
  meaning := fun a => ∃ i b, oi D i b = a ∧ (D.obj i).model.meaning b
  valid := fun e a => ∃ i f b, ei D i f = e ∧ oi D i b = a ∧ (D.obj i).model.valid f b
  valid_sound := by
    rintro e a ⟨i, f, b, _, hb, hv⟩
    exact ⟨i, b, hb, (D.obj i).model.valid_sound f b hv⟩
  depends := fun a b => ∃ i c d, oi D i c = a ∧ oi D i d = b ∧ (D.obj i).model.depends c d

def modelLeg (D : Diagram.{u}) (i : D.Index) : ModelMap (D.obj i).model (model D) where
  obligation := oi D i
  evidence := ei D i
  stratum_preserved := fun _ => rfl
  meaning_preserved := fun a h => ⟨i, a, rfl, h⟩
  valid_preserved := fun e a h => ⟨i, e, a, rfl, rfl, h⟩
  depends_preserved := fun a b h => ⟨i, a, b, rfl, rfl, h⟩

def vertex (D : Diagram.{u}) : Object.{u} where
  model := model D
  ledger := fun x => ∃ i y, (D.obj i).ledger y ∧ (modelLeg D i).fact y = x
  sound := by
    rintro x ⟨i, y, hy, rfl⟩
    exact (modelLeg D i).interpretation_preserved y ((D.obj i).sound y hy)

def leg (D : Diagram.{u}) (i : D.Index) : Hom (D.obj i) (vertex D) where
  base := modelLeg D i
  preserves := fun y hy => ⟨i, y, hy, rfl⟩

def cocone (D : Diagram.{u}) : Cocone D where
  vertex := vertex D
  leg := leg D
  commutes := by
    intro i j e
    apply hom_ext
    apply model_ext
    · funext a
      exact (Quot.sound (ObligationRel.edge e a)).symm
    · funext a
      exact (Quot.sound (EvidenceRel.edge e a)).symm

def descendO {D : Diagram.{u}} (C : Cocone D) : OQ D → C.vertex.model.Obligation :=
  Quot.lift (fun a : RawObligation D => (C.leg a.1).base.obligation a.2) (by
    intro a b h
    cases h with
    | edge e a => exact (congrArg (fun f => f.base.obligation a) (C.commutes e)).symm)

def descendE {D : Diagram.{u}} (C : Cocone D) : EQ D → C.vertex.model.Evidence :=
  Quot.lift (fun a : RawEvidence D => (C.leg a.1).base.evidence a.2) (by
    intro a b h
    cases h with
    | edge e a => exact (congrArg (fun f => f.base.evidence a) (C.commutes e)).symm)

def descendModel {D : Diagram.{u}} (C : Cocone D) : ModelMap (model D) C.vertex.model where
  obligation := descendO C
  evidence := descendE C
  stratum_preserved := by
    intro a
    refine Quot.inductionOn a ?_
    intro b
    exact (C.leg b.1).base.stratum_preserved b.2
  meaning_preserved := by
    rintro a ⟨i, b, rfl, hb⟩
    exact (C.leg i).base.meaning_preserved b hb
  valid_preserved := by
    rintro e a ⟨i, f, b, rfl, rfl, h⟩
    exact (C.leg i).base.valid_preserved f b h
  depends_preserved := by
    rintro a b ⟨i, c, d, rfl, rfl, h⟩
    exact (C.leg i).base.depends_preserved c d h

def descend {D : Diagram.{u}} (C : Cocone D) : Hom (vertex D) C.vertex where
  base := descendModel C
  preserves := by
    rintro x ⟨i, y, hy, rfl⟩
    have h := (C.leg i).preserves y hy
    cases y <;> exact h

theorem descend_factors {D : Diagram.{u}} (C : Cocone D) (i : D.Index) :
    comp (descend C) (leg D i) = C.leg i := by
  apply hom_ext
  apply model_ext <;> rfl

theorem descend_unique {D : Diagram.{u}} (C : Cocone D)
    (f : Hom (vertex D) C.vertex)
    (h : ∀ i, comp f (leg D i) = C.leg i) : f = descend C := by
  apply hom_ext
  apply model_ext
  · funext a
    refine Quot.inductionOn a ?_
    intro b
    exact congrArg (fun g => g.base.obligation b.2) (h b.1)
  · funext a
    refine Quot.inductionOn a ?_
    intro b
    exact congrArg (fun g => g.base.evidence b.2) (h b.1)

structure Colimit (D : Diagram.{u}) where
  cocone : Cocone D
  descend : ∀ C : Cocone D, Hom cocone.vertex C.vertex
  factors : ∀ (C : Cocone D) i, comp (descend C) (cocone.leg i) = C.leg i
  unique : ∀ (C : Cocone D) (f : Hom cocone.vertex C.vertex),
    (∀ i, comp f (cocone.leg i) = C.leg i) → f = descend C

/-- Small cocompleteness in the declared sound semantic category. -/
def colimit (D : Diagram.{u}) : Colimit D :=
  ⟨cocone D, descend, descend_factors, descend_unique⟩

def closedCocone (D : Diagram.{u}) : Cocone D where
  vertex := reflect (vertex D)
  leg := fun i => comp (unit (vertex D)) (leg D i)
  commutes := by
    intro i j e
    rw [← comp_assoc]
    exact congrArg (fun f => comp (unit (vertex D)) f) ((cocone D).commutes e)

structure ClosedColimit (D : Diagram.{u}) where
  cocone : Cocone D
  closed : IsClosed cocone.vertex
  descend : ∀ C : Cocone D, IsClosed C.vertex → Hom cocone.vertex C.vertex
  factors : ∀ (C : Cocone D) (h : IsClosed C.vertex) i,
    comp (descend C h) (cocone.leg i) = C.leg i
  unique : ∀ (C : Cocone D) (h : IsClosed C.vertex) (f : Hom cocone.vertex C.vertex),
    (∀ i, comp f (cocone.leg i) = C.leg i) → f = descend C h

def closedColimit (D : Diagram.{u}) : ClosedColimit D where
  cocone := closedCocone D
  closed := reflect_closed (vertex D)
  descend := fun C h => extend h (descend C)
  factors := by
    intro C h i
    change comp (extend h (descend C)) (comp (unit (vertex D)) (leg D i)) = C.leg i
    rw [comp_assoc, extend_factors, descend_factors]
  unique := by
    intro C h f hf
    apply extend_unique h (descend C) f
    apply descend_unique C
    intro i
    rw [← comp_assoc]
    exact hf i

/-- Local audit discharge survives the unreflected semantic colimit. -/
theorem fullyDischarged_vertex (D : Diagram.{u})
    (h : ∀ i, FullyDischarged (D.obj i).model (D.obj i).ledger) :
    FullyDischarged (vertex D).model (vertex D).ledger := by
  intro a ha
  obtain ⟨i, y, hy, heq⟩ := ha
  cases y with
  | declared b =>
      have hb : oi D i b = a := Fact.declared.inj heq
      exact ⟨i, .discharged b, h i b hy, congrArg Fact.discharged hb⟩
  | registered b => cases heq
  | certificate e b => cases heq
  | discharged b => cases heq

/-- Every quotient obligation comes from a stage. Total declaration therefore
passes to the colimit; this is the regime of PaperAuditAdapter. -/
theorem totallyDeclared_vertex (D : Diagram.{u})
    (h : ∀ i a, (D.obj i).ledger (.declared a)) :
    ∀ a, (vertex D).ledger (.declared a) := by
  intro a
  refine Quot.inductionOn a ?_
  intro b
  exact ⟨b.1, .declared b.2, h b.1 b.2, rfl⟩

/-- No new unpaid obligations arise for totally declared, fully discharged
stage ledgers. This proves an actual source for the reflected readiness gate. -/
theorem ready_vertex (D : Diagram.{u})
    (hd : ∀ i a, (D.obj i).ledger (.declared a))
    (hp : ∀ i, FullyDischarged (D.obj i).model (D.obj i).ledger) :
    EvidenceReady (vertex D).model (vertex D).ledger := by
  intro a _
  exact Or.inl (fullyDischarged_vertex D hp a (totallyDeclared_vertex D hd a))

theorem reflected_colimit_fullyDischarged (D : Diagram.{u})
    (hd : ∀ i a, (D.obj i).ledger (.declared a))
    (hp : ∀ i, FullyDischarged (D.obj i).model (D.obj i).ledger) :
    FullyDischarged (reflect (vertex D)).model (reflect (vertex D)).ledger :=
  (ready_landing (vertex D) (ready_vertex D hd hp)).2

end SixBirdsNeedles.AOR.EvidenceColimit
