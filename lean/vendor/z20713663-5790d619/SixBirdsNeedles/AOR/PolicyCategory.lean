import SixBirdsNeedles.AOR.KernelReflection

/-! A nonthin category retaining the full typed certificate, including its
status and payload, over a fixed application theory. Ordinary existential
meaning preservation alone is insufficient for arbitrary consumer policies. -/
namespace SixBirdsNeedles.AOR.PolicyCategory
open SixBirdsNeedles.AOR
universe u

structure Object (T : AuditKernel.Theory.{u}) where
  base : ScopedEvidence.Object (KernelReflection.scope T)
  decode : base.base.model.Evidence → AuditKernel.Certificate T
  valid_label : ∀ e a, base.base.model.valid e a → (decode e).1 = base.label a

structure Hom {T : AuditKernel.Theory.{u}} (A B : Object T) where
  base : ScopedEvidence.Hom A.base B.base
  decode_eq : ∀ e, B.decode (base.base.base.evidence e) = A.decode e

theorem hom_ext {T : AuditKernel.Theory.{u}} {A B : Object T} {f g : Hom A B}
    (h : f.base = g.base) : f = g := by
  cases f; cases g; cases h; rfl

def identity {T : AuditKernel.Theory.{u}} (A : Object T) : Hom A A :=
  ⟨ScopedEvidence.identity A.base, fun _ => rfl⟩

def comp {T : AuditKernel.Theory.{u}} {A B C : Object T}
    (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨ScopedEvidence.comp g.base f.base, fun e => (g.decode_eq _).trans (f.decode_eq e)⟩

theorem comp_left_id {T : AuditKernel.Theory.{u}} {A B : Object T} (f : Hom A B) :
    comp (identity B) f = f := hom_ext (ScopedEvidence.comp_left_id f.base)

theorem comp_right_id {T : AuditKernel.Theory.{u}} {A B : Object T} (f : Hom A B) :
    comp f (identity A) = f := hom_ext (ScopedEvidence.comp_right_id f.base)

theorem comp_assoc {T : AuditKernel.Theory.{u}} {A B C D : Object T}
    (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp h (comp g f) = comp (comp h g) f :=
  hom_ext (ScopedEvidence.comp_assoc h.base g.base f.base)

def present {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T) : Object T where
  base := KernelReflection.present S
  decode := id
  valid_label := fun _ _ h => h

def reflect {T : AuditKernel.Theory.{u}} (A : Object T) : Object T where
  base := ScopedEvidence.reflect A.base
  decode := A.decode
  valid_label := A.valid_label

def unit {T : AuditKernel.Theory.{u}} (A : Object T) : Hom A (reflect A) :=
  ⟨ScopedEvidence.unit A.base, fun _ => rfl⟩

def extend {T : AuditKernel.Theory.{u}} {A B : Object T}
    (hB : EvidenceReflection.IsClosed B.base.base) (f : Hom A B) : Hom (reflect A) B :=
  ⟨ScopedEvidence.extend hB f.base, f.decode_eq⟩

theorem extend_factors {T : AuditKernel.Theory.{u}} {A B : Object T}
    (hB : EvidenceReflection.IsClosed B.base.base) (f : Hom A B) :
    comp (extend hB f) (unit A) = f := hom_ext (ScopedEvidence.extend_factors hB f.base)

theorem extend_unique {T : AuditKernel.Theory.{u}} {A B : Object T}
    (hB : EvidenceReflection.IsClosed B.base.base) (f : Hom A B) (g : Hom (reflect A) B)
    (h : comp g (unit A) = f) : g = extend hB f :=
  hom_ext (ScopedEvidence.extend_unique hB f.base g.base (congrArg Hom.base h))

theorem reflection_universal {T : AuditKernel.Theory.{u}} {A B : Object T}
    (hB : EvidenceReflection.IsClosed B.base.base) (f : Hom A B) :
    ∃ g : Hom (reflect A) B, comp g (unit A) = f ∧
      ∀ g', comp g' (unit A) = f → g' = g :=
  ⟨extend hB f, extend_factors hB f, fun g' h => extend_unique hB f g' h⟩

def map {T : AuditKernel.Theory.{u}} {A B : Object T} (f : Hom A B) :
    Hom (reflect A) (reflect B) :=
  extend (EvidenceReflection.reflect_closed B.base.base) (comp (unit B) f)

theorem map_identity {T : AuditKernel.Theory.{u}} (A : Object T) :
    map (identity A) = identity (reflect A) := hom_ext (ScopedEvidence.map_identity A.base)

theorem map_comp {T : AuditKernel.Theory.{u}} {A B C : Object T} (g : Hom B C) (f : Hom A B) :
    map (comp g f) = comp (map g) (map f) := hom_ext (ScopedEvidence.map_comp g.base f.base)

theorem unit_natural {T : AuditKernel.Theory.{u}} {A B : Object T} (f : Hom A B) :
    comp (map f) (unit A) = comp (unit B) f := hom_ext (ScopedEvidence.unit_natural f.base)

def counit {T : AuditKernel.Theory.{u}} {A : Object T}
    (hA : EvidenceReflection.IsClosed A.base.base) : Hom (reflect A) A := extend hA (identity A)

theorem triangle_left {T : AuditKernel.Theory.{u}} (A : Object T) :
    comp (counit (EvidenceReflection.reflect_closed A.base.base)) (map (unit A)) = identity (reflect A) :=
  hom_ext (ScopedEvidence.triangle_left A.base)

theorem triangle_right {T : AuditKernel.Theory.{u}} {A : Object T}
    (hA : EvidenceReflection.IsClosed A.base.base) :
    comp (counit hA) (unit A) = identity A := extend_factors hA (identity A)

def Accepted {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (c : AuditKernel.Certificate T) : Prop :=
  P.accepts c.1 c.2.1

def Delivered {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (A : Object T) (a : A.base.base.model.Obligation) : Prop :=
  A.base.base.ledger (.declared a) ∧
    ∃ e, A.base.base.ledger (.certificate e a) ∧ Accepted P (A.decode e)

theorem delivery_sound {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (A : Object T) (a : A.base.base.model.Obligation)
    (h : Delivered P A a) : Target (A.base.label a) := by
  obtain ⟨_,e,he,ha⟩ := h
  have hv := A.base.base.sound (.certificate e a) he
  have hl := A.valid_label e a hv
  have ht := P.sound (A.decode e).1 (A.decode e).2.1 ha
    (T.payload_sound _ _ (A.decode e).2.2)
  exact hl ▸ ht

theorem delivery_map {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) {A B : Object T} (f : Hom A B)
    (a : A.base.base.model.Obligation) :
    Delivered P A a → Delivered P B (f.base.base.base.obligation a) := by
  rintro ⟨hd,e,he,ha⟩
  refine ⟨f.base.base.preserves _ hd, f.base.base.base.evidence e,
    f.base.base.preserves _ he, ?_⟩
  rw [f.decode_eq]; exact ha

theorem kernel_delivery_iff {T : AuditKernel.Theory.{u}} {Target : T.Record → Prop}
    (P : AuditKernel.Policy T Target) (S : AuditKernel.State T) (r : T.Record) :
    Delivered P (reflect (present S)) r ↔ AuditKernel.Delivered P S r := by
  constructor
  · rintro ⟨hd,⟨a,s,p⟩,he,ha⟩
    have hh := (EvidenceAudit.certificate_iff_seed (AuditKernel.model T) (AuditKernel.seed S)
      ⟨a,s,p⟩ r).mp he
    have hr : a = r := hh.2
    cases hr
    exact ⟨(AuditKernel.declared_iff S r).mp hd,s,p,hh.1,ha⟩
  · rintro ⟨hr,s,p,hp,ha⟩
    refine ⟨(AuditKernel.declared_iff S r).mpr hr, ⟨r,s,p⟩, ?_, ha⟩
    exact (EvidenceAudit.certificate_iff_seed _ _ _ _).mpr ⟨hp,rfl⟩

def operationMap {T : AuditKernel.Theory.{u}} (S : AuditKernel.State T)
    (B : WitnessOperations.Batch T) : Hom (present S) (present (WitnessOperations.applyBatch S B)) :=
  ⟨KernelReflection.operationMap S B, fun _ => rfl⟩

end SixBirdsNeedles.AOR.PolicyCategory
