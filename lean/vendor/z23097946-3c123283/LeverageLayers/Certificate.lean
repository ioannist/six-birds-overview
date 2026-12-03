import LeverageLayers.Imports

namespace LeverageLayers
universe u v w
/-- L1-D1. Bibliographic fields are intentionally outside the predicate. -/
structure Translation (X : Type u) where
  P : X → Prop
  Y : Type v
  τ : X → Y
  Q : Y → Prop
  faithful : ∀ x, P x ↔ Q (τ x)

/-- L1-D2, including intermediate-target certificates. -/
structure Certificate {X : Type u} (S R : X → Prop) where
  A : Type w
  e : X → A
  H : A → Prop
  G : A → Prop
  applicable : ∀ x, S x → H (e x)
  law : ∀ a, H a → G a
  returns : ∀ x, S x → G (e x) → R x

abbrev ClosureCertificate {X : Type u} (tr : Translation.{u,v} X) (S : X → Prop) :=
  Certificate S (fun x => tr.Q (tr.τ x))

theorem Certificate.conclusion {X : Type u} {S R : X → Prop}
    (c : Certificate S R) : ∀ x, S x → R x :=
  fun x hx => c.returns x hx (c.law _ (c.applicable x hx))

/-- L1-T0. -/
theorem certificate_soundness {X : Type u} (tr : Translation X) {S : X → Prop}
    (c : ClosureCertificate tr S) : ∀ x, S x → tr.P x :=
  fun x hx => (tr.faithful x).mpr (c.conclusion x hx)

/-- L1-D3 / L1-T1.1: the composite retains precisely the second ambient. -/
def Certificate.sequential {X : Type u} {S R Q : X → Prop}
    (c : Certificate S R) {A₂ : Type w} (e₂ : X → A₂) (H₂ G₂ : A₂ → Prop)
    (bridge : ∀ x, S x → R x → H₂ (e₂ x))
    (law₂ : ∀ a, H₂ a → G₂ a) (ret₂ : ∀ x, S x → G₂ (e₂ x) → Q x) :
    Certificate S Q where
  A := A₂
  e := e₂
  H := H₂
  G := G₂
  applicable := fun x hx => bridge x hx (c.conclusion x hx)
  law := law₂
  returns := ret₂

/-- L1-T1.2. -/
def Certificate.conjunctive {X : Type u} {S R₁ R₂ : X → Prop}
    (c₁ : Certificate S R₁) (c₂ : Certificate S R₂) :
    Certificate S (fun x => R₁ x ∧ R₂ x) where
  A := c₁.A × c₂.A
  e := fun x => (c₁.e x, c₂.e x)
  H := fun a => c₁.H a.1 ∧ c₂.H a.2
  G := fun a => c₁.G a.1 ∧ c₂.G a.2
  applicable := fun x hx => ⟨c₁.applicable x hx, c₂.applicable x hx⟩
  law := fun a h => ⟨c₁.law a.1 h.1, c₂.law a.2 h.2⟩
  returns := fun x hx h => ⟨c₁.returns x hx h.1, c₂.returns x hx h.2⟩
end LeverageLayers
