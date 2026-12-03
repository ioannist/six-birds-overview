import SixBirdsSAU.Framework
import SixBirdsSAU.Theory

/-!
Shared records for SAU case-study proofs.
-/

namespace SixBirdsSAU
namespace Cases

structure FactorizationDefect {α β γ : Type u} (q : α → β) (u : α → γ) where
  left : α
  right : α
  sameLower : q left = q right
  splitUpper : u left ≠ u right

def Descends {α β : Type u} (q : α → β) (u : α → α) (lower : β → β) : Prop :=
  ∀ x, q (u x) = lower (q x)

/-- Stronger exact-descent record for `def:sau-exact-descent`.

It keeps the existing commuting-square condition and adds uniqueness of the
lower expression on the image of the quotient/lens.
-/
structure ExactDescends {α β : Type u} (q : α → β) (u : α → α) where
  lower : β → β
  commutes : Descends q u lower
  uniquenessOnImage :
    ∀ lower' : β → β,
      Descends q u lower' →
      ∀ y : β, (∃ x : α, q x = y) → lower' y = lower y

/-- A split pair excludes every lower update, not just a selected candidate. -/
theorem FactorizationDefect.noFactor {α β γ : Type u} {q : α → β} {u : α → γ}
    (w : FactorizationDefect q u) : ¬ ∃ lower : β → γ, ∀ x, u x = lower (q x) := by
  rintro ⟨lower, h⟩
  apply w.splitUpper
  rw [h w.left, w.sameLower, ← h w.right]

def exactDescends_of_descends {α β : Type u} {q : α → β} {u : α → α}
    (lower : β → β) (h : Descends q u lower) : ExactDescends q u := by
  refine ⟨lower, h, ?_⟩
  intro lower' h' y hy
  obtain ⟨x, rfl⟩ := hy
  exact (h' x).symm.trans (h x)

/-- Empty defects yield a total factor when the output admits a default value.
This qualification matters when the old interface is not surjective.
-/
theorem factor_iff_fiber_constant {α β γ : Type u} [Nonempty γ]
    (q : α → β) (u : α → γ) :
    (∃ lower : β → γ, ∀ x, u x = lower (q x)) ↔
      (∀ a b, q a = q b → u a = u b) := by
  constructor
  · rintro ⟨lower, h⟩ a b hab
    rw [h a, hab, ← h b]
  · intro h
    classical
    let lower : β → γ := fun y =>
      if hy : ∃ x, q x = y then u (Classical.choose hy) else Classical.choice inferInstance
    refine ⟨lower, ?_⟩
    intro x
    have hx : ∃ a, q a = q x := ⟨x, rfl⟩
    change u x = (if hy : ∃ a, q a = q x then
      u (Classical.choose hy) else Classical.choice inferInstance)
    rw [dif_pos hx]
    exact h x (Classical.choose hx) (Classical.choose_spec hx).symm

/-- Without output inhabitation, absence of split pairs need not give a total factor. -/
theorem empty_output_factorization_counterexample :
    (∀ a b : Empty, (fun _ : Empty => ()) a = (fun _ : Empty => ()) b → a = b) ∧
    ¬ ∃ lower : Unit → Empty, ∀ x : Empty, x = lower () := by
  constructor
  · intro a
    exact Empty.elim a
  · rintro ⟨lower, _⟩
    exact Empty.elim (lower ())

structure CaseCertificate where
  label : Framework.ProfileLabel
  strict : Prop
  useful : Prop
  audited : Prop

structure ProjectionWitness where
  carrier : Type
  visible : Prop
  strict : Prop
  useful : Prop
  audited : Prop

end Cases
end SixBirdsSAU
