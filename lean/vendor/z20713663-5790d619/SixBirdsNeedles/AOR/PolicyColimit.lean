import SixBirdsNeedles.AOR.PolicyCategory

/-! Small colimits with exact certificate decoding. Quotient evidence retains
its record, status and payload, so every consumer policy has a well-defined
acceptance test. No accepted witness is manufactured by quotienting or closure. -/
namespace SixBirdsNeedles.AOR.PolicyColimit
open SixBirdsNeedles.AOR
open PolicyCategory
universe u

structure Diagram (T : AuditKernel.Theory.{u}) where
  Index : Type u
  Edge : Index → Index → Type u
  obj : Index → Object T
  arrow : ∀ {i j}, Edge i j → Hom (obj i) (obj j)

def erase {T : AuditKernel.Theory.{u}} (D : Diagram T) :
    ScopedEvidence.Diagram (KernelReflection.scope T) where
  Index := D.Index
  Edge := D.Edge
  obj := fun i => (D.obj i).base
  arrow := fun e => (D.arrow e).base

def decode {T : AuditKernel.Theory.{u}} (D : Diagram T) :
    EvidenceColimit.EQ (ScopedEvidence.erase (erase D)) → AuditKernel.Certificate T :=
  Quot.lift (fun e : EvidenceColimit.RawEvidence (ScopedEvidence.erase (erase D)) =>
    (D.obj e.1).decode e.2) (by
      intro a b h
      cases h with
      | edge e c => exact ((D.arrow e).decode_eq c).symm)

def vertex {T : AuditKernel.Theory.{u}} (D : Diagram T) : Object T where
  base := ScopedEvidence.vertex (erase D)
  decode := decode D
  valid_label := by
    rintro e a ⟨i,c,b,rfl,rfl,h⟩
    exact (D.obj i).valid_label c b h

def leg {T : AuditKernel.Theory.{u}} (D : Diagram T) (i : D.Index) : Hom (D.obj i) (vertex D) :=
  ⟨ScopedEvidence.leg (erase D) i, fun _ => rfl⟩

structure Cocone {T : AuditKernel.Theory.{u}} (D : Diagram T) where
  vertex : Object T
  leg : ∀ i, Hom (D.obj i) vertex
  commutes : ∀ {i j} (e : D.Edge i j), comp (leg j) (D.arrow e) = leg i

def eraseCocone {T : AuditKernel.Theory.{u}} {D : Diagram T} (C : Cocone D) :
    ScopedEvidence.Cocone (erase D) where
  vertex := C.vertex.base
  leg := fun i => (C.leg i).base
  commutes := fun e => congrArg Hom.base (C.commutes e)

def cocone {T : AuditKernel.Theory.{u}} (D : Diagram T) : Cocone D where
  vertex := vertex D
  leg := leg D
  commutes := fun e => hom_ext ((ScopedEvidence.cocone (erase D)).commutes e)

def descend {T : AuditKernel.Theory.{u}} {D : Diagram T} (C : Cocone D) :
    Hom (vertex D) C.vertex where
  base := ScopedEvidence.descend (eraseCocone C)
  decode_eq := by
    intro e
    refine Quot.inductionOn e ?_
    intro c
    exact (C.leg c.1).decode_eq c.2

structure Colimit {T : AuditKernel.Theory.{u}} (D : Diagram T) where
  cocone : Cocone D
  descend : ∀ C : Cocone D, Hom cocone.vertex C.vertex
  factors : ∀ (C : Cocone D) i, comp (descend C) (cocone.leg i) = C.leg i
  unique : ∀ (C : Cocone D) (f : Hom cocone.vertex C.vertex),
    (∀ i, comp f (cocone.leg i) = C.leg i) → f = descend C

/-- The universal property holds in the category of certificate-preserving
maps itself, not merely after forgetting the status and payload. -/
def colimit {T : AuditKernel.Theory.{u}} (D : Diagram T) : Colimit D where
  cocone := cocone D
  descend := descend
  factors := fun C i => hom_ext ((ScopedEvidence.colimit (erase D)).factors (eraseCocone C) i)
  unique := fun C f h => hom_ext ((ScopedEvidence.colimit (erase D)).unique
    (eraseCocone C) f.base (fun i => congrArg Hom.base (h i)))

def closedCocone {T : AuditKernel.Theory.{u}} (D : Diagram T) : Cocone D where
  vertex := reflect (vertex D)
  leg := fun i => comp (unit (vertex D)) (leg D i)
  commutes := by
    intro i j e
    rw [← comp_assoc]
    exact congrArg (fun f => comp (unit (vertex D)) f) ((cocone D).commutes e)

structure ClosedColimit {T : AuditKernel.Theory.{u}} (D : Diagram T) where
  cocone : Cocone D
  closed : EvidenceReflection.IsClosed cocone.vertex.base.base
  descend : ∀ C : Cocone D, EvidenceReflection.IsClosed C.vertex.base.base → Hom cocone.vertex C.vertex
  factors : ∀ (C : Cocone D) (h : EvidenceReflection.IsClosed C.vertex.base.base) i,
    comp (descend C h) (cocone.leg i) = C.leg i
  unique : ∀ (C : Cocone D) (h : EvidenceReflection.IsClosed C.vertex.base.base)
    (f : Hom cocone.vertex C.vertex), (∀ i, comp f (cocone.leg i) = C.leg i) → f = descend C h

def closedColimit {T : AuditKernel.Theory.{u}} (D : Diagram T) : ClosedColimit D where
  cocone := closedCocone D
  closed := EvidenceReflection.reflect_closed (vertex D).base.base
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

theorem delivery_in_colimit {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (D : Diagram T) (i : D.Index)
    (a : (D.obj i).base.base.model.Obligation) (h : Delivered P (D.obj i) a) :
    Delivered P (reflect (vertex D)) ((leg D i).base.base.base.obligation a) :=
  delivery_map P (comp (unit (vertex D)) (leg D i)) a h

/-- Even after inference closure, any accepted colimit certificate has an
accepted stage origin. The origin need not have been declared at that stage;
declaration and certification are separate ledger facts. -/
theorem accepted_origin {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (D : Diagram T)
    (a : (vertex D).base.base.model.Obligation)
    (h : Delivered P (reflect (vertex D)) a) :
    ∃ i b e, (D.obj i).base.base.ledger (.certificate e b) ∧
      Accepted P ((D.obj i).decode e) ∧ (leg D i).base.base.base.obligation b = a := by
  obtain ⟨_,e,he,ha⟩ := h
  have hs := (EvidenceAudit.certificate_iff_seed _ _ e a).mp he
  obtain ⟨i,y,hy,hyq⟩ := hs
  cases y with
  | certificate c b =>
    have hh := EvidenceAudit.Fact.certificate.inj hyq
    obtain ⟨hc,hb⟩ := hh
    subst e
    exact ⟨i,b,c,hy,ha,hb⟩
  | declared b => cases hyq
  | registered b => cases hyq
  | discharged b => cases hyq

theorem no_accepted_origin_no_delivery {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (D : Diagram T)
    (h : ∀ i b e, (D.obj i).base.base.ledger (.certificate e b) →
      ¬ Accepted P ((D.obj i).decode e)) :
    ∀ a, ¬ Delivered P (reflect (vertex D)) a := by
  intro a ha
  obtain ⟨i,b,e,he,hp,_⟩ := accepted_origin P D a ha
  exact h i b e he hp

/-- All-record delivery is preserved when every stage record is delivered.
No full-discharge flag is substituted for this policy-specific hypothesis. -/
theorem total_delivery_colimit {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (D : Diagram T)
    (h : ∀ i a, Delivered P (D.obj i) a) :
    ∀ a, Delivered P (reflect (vertex D)) a := by
  intro a
  refine Quot.inductionOn a ?_
  intro b
  exact delivery_in_colimit P D b.1 b.2 (h b.1 b.2)

end SixBirdsNeedles.AOR.PolicyColimit
