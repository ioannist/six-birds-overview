import Mathlib.Logic.Equiv.Basic
import SPT.Idempotent

namespace SPT

universe u

variable {α : Type u}

def PackEq (e : α → α) (x y : α) : Prop := e x = e y

theorem packEq_refl (e : α → α) (x : α) : PackEq e x x := by
  rfl

theorem packEq_symm {e : α → α} {x y : α} : PackEq e x y → PackEq e y x := by
  intro h
  simpa [PackEq] using h.symm

theorem packEq_trans {e : α → α} {x y z : α} :
    PackEq e x y → PackEq e y z → PackEq e x z := by
  intro hxy hyz
  exact hxy.trans hyz

theorem packEq_to_package {e : α → α} (h : Idempotent e) (x : α) : PackEq e x (e x) := by
  simpa [PackEq] using (h x).symm

theorem packEq_iff_packEq_apply {e : α → α} (h : Idempotent e) (x y : α) :
    PackEq e x y ↔ PackEq e (e x) (e y) := by
  constructor
  · intro hxy
    simpa [PackEq, h x, h y] using hxy
  · intro hxy
    simpa [PackEq, h x, h y] using hxy

/-- Equality of packages is an equivalence even without idempotence. -/
def packSetoid (e : α → α) : Setoid α where
  r := PackEq e
  iseqv := ⟨packEq_refl e, packEq_symm, packEq_trans⟩

/-- The quotient by equality of packages is *exactly* the fixed-point type
    for an idempotent. No approximate-idempotence claim is made. -/
def packQuotientEquiv {e : α → α} (he : Idempotent e) :
    Quotient (packSetoid e) ≃ Fix e where
  toFun := Quotient.lift (r he) (fun _ _ hxy => Subtype.ext hxy)
  invFun := fun x => Quotient.mk (packSetoid e) (i x)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    apply Quotient.sound
    exact he x
  right_inv := by
    intro x
    apply Subtype.ext
    exact x.property

/-- The claim that every point equals its package in the quotient needs *exact*
    idempotence; approximate idempotence cannot supply this conclusion. -/
theorem packEq_to_package_iff (e : α → α) :
    (∀ x, PackEq e x (e x)) ↔ Idempotent e := by
  constructor
  · intro h x
    exact (h x).symm
  · intro h
    exact packEq_to_package h

universe v w
variable {β : Type v} {γ : Type w}

/-- An explicit commuting square, not merely a shared prototype convention. -/
def PackagingRespecting (e : α → α) (e' : β → β) (h : α → β) : Prop :=
  ∀ x, h (e x) = e' (h x)

theorem packagingRespecting_preserves {e : α → α} {e' : β → β}
    {h : α → β} (hh : PackagingRespecting e e' h) {x y : α}
    (hxy : PackEq e x y) : PackEq e' (h x) (h y) := by
  change e' (h x) = e' (h y)
  rw [← hh x, ← hh y]
  exact congrArg h hxy

theorem packagingRespecting_comp {e : α → α} {e' : β → β} {e'' : γ → γ}
    {h : α → β} {k : β → γ} (hh : PackagingRespecting e e' h)
    (hk : PackagingRespecting e' e'' k) : PackagingRespecting e e'' (k ∘ h) := by
  intro x
  change k (h (e x)) = e'' (k (h x))
  rw [hh x, hk (h x)]

/-- Injectivity supplies reflection of equivalence as well as preservation. -/
theorem packagingRespecting_iff {e : α → α} {e' : β → β} {h : α → β}
    (hh : PackagingRespecting e e' h) (hinj : Function.Injective h) (x y : α) :
    PackEq e x y ↔ PackEq e' (h x) (h y) := by
  constructor
  · exact packagingRespecting_preserves hh
  · intro hxy
    apply hinj
    exact (hh x).trans (hxy.trans (hh y).symm)

/-- A genuine bijective reencoding gives mutually commuting presentations. -/
def transportPackage (c : α ≃ β) (e : α → α) : β → β :=
  fun y => c (e (c.symm y))

theorem transportPackage_respects (c : α ≃ β) (e : α → α) :
    PackagingRespecting e (transportPackage c e) c := by
  intro x
  simp [transportPackage]

theorem transportPackage_idempotent (c : α ≃ β) {e : α → α}
    (he : Idempotent e) : Idempotent (transportPackage c e) := by
  intro y
  simp only [transportPackage, Equiv.symm_apply_apply]
  exact congrArg c (he (c.symm y))

end SPT
