import SPT.Idempotent
import Mathlib.Data.Set.Image

namespace SPT

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-- A readout is representable after an observation only if it is constant on
    that observation's fibers. This is a mathematical condition, not a source
    supplying the readout. -/
def DescendsThrough (d : α → β) (h : α → γ) : Prop :=
  ∀ x y, d x = d y → h x = h y

theorem factor_implies_descent (d : α → β) (h : α → γ) (g : β → γ)
    (hg : ∀ x, g (d x) = h x) : DescendsThrough d h := by
  intro x y hxy
  rw [← hg x, ← hg y, hxy]

/-- Factoring on the actual image requires no inhabitant outside the image.
    This avoids a false total-factorization claim for empty answer types. -/
noncomputable def imageDescentFactor (d : α → β) (h : α → γ) : Set.range d → γ :=
  fun y => h (Classical.choose y.property)

theorem imageDescentFactor_returns (d : α → β) (h : α → γ)
    (hd : DescendsThrough d h) (x : α) :
    imageDescentFactor d h ⟨d x, ⟨x, rfl⟩⟩ = h x := by
  apply hd
  exact Classical.choose_spec (show d x ∈ Set.range d from ⟨x, rfl⟩)

theorem image_factor_iff_descent (d : α → β) (h : α → γ) :
    (∃ g : Set.range d → γ, ∀ x, g ⟨d x, ⟨x, rfl⟩⟩ = h x) ↔
      DescendsThrough d h := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    rw [← hg x, ← hg y]
    apply congrArg g
    exact Subtype.ext hxy
  · intro hd
    exact ⟨imageDescentFactor d h, imageDescentFactor_returns d h hd⟩

theorem image_factor_unique (d : α → β) (h : α → γ)
    (g k : Set.range d → γ)
    (hg : ∀ x, g ⟨d x, ⟨x, rfl⟩⟩ = h x)
    (hk : ∀ x, k ⟨d x, ⟨x, rfl⟩⟩ = h x) : g = k := by
  funext y
  rcases y with ⟨y, ⟨x, rfl⟩⟩
  exact (hg x).trans (hk x).symm

/-- Extending a factor to unused labels needs an explicit default answer. -/
noncomputable def totalDescentFactor (d : α → β) (h : α → γ) (default : γ) : β → γ := by
  classical
  exact fun y => if hy : y ∈ Set.range d then imageDescentFactor d h ⟨y, hy⟩ else default

theorem totalDescentFactor_returns (d : α → β) (h : α → γ) (default : γ)
    (hd : DescendsThrough d h) (x : α) :
    totalDescentFactor d h default (d x) = h x := by
  classical
  simp only [totalDescentFactor, dif_pos (show d x ∈ Set.range d from ⟨x, rfl⟩)]
  exact imageDescentFactor_returns d h hd x

/-- This uses the actual exact fixed-point carrier and a fiber-supported section.
    It is the deterministic evolve-forget-reinject constructor. -/
def ExactEmpiricalPresentation (d e : α → α) : Prop :=
  ∃ f : α → Fix e, ∃ j : Fix e → α,
    (∀ q, f (j q) = q) ∧ ∀ x, j (f (d x)) = e x

theorem exactPresentation_implies_descent {d e : α → α}
    (h : ExactEmpiricalPresentation d e) : DescendsThrough d e := by
  rcases h with ⟨f, j, _, he⟩
  exact factor_implies_descent d e (j ∘ f) he

/-- If packaging survives the dynamics, its own fixed-point retraction supplies
    a concrete presentation. The prototypes are the fixed points themselves. -/
theorem exactPresentation_of_compatible {d e : α → α} (he : Idempotent e)
    (hcompat : ∀ x, e (d x) = e x) : ExactEmpiricalPresentation d e := by
  refine ⟨r he, i, ?_, ?_⟩
  · intro q
    apply Subtype.ext
    exact q.property
  · intro x
    exact hcompat x

/-- If an evolved state is already a source package, reinjection must leave
    that state fixed. This is the second independent representation obligation. -/
def FixedReturnCompatible (d e : α → α) : Prop :=
  ∀ x, e (d x) = d x → e x = d x

noncomputable def sourcePackageLens (d e : α → α) (he : Idempotent e) : α → Fix e := by
  classical
  exact fun z => if hz : z ∈ Set.range d then r he (Classical.choose hz) else r he z

theorem sourcePackageLens_after_dynamics (d e : α → α) (he : Idempotent e)
    (hd : DescendsThrough d e) (x : α) : sourcePackageLens d e he (d x) = r he x := by
  classical
  apply Subtype.ext
  simp only [sourcePackageLens, dif_pos (show d x ∈ Set.range d from ⟨x, rfl⟩)]
  apply hd
  exact Classical.choose_spec (show d x ∈ Set.range d from ⟨x, rfl⟩)

theorem sourcePackageLens_section (d e : α → α) (he : Idempotent e)
    (hc : FixedReturnCompatible d e) (q : Fix e) : sourcePackageLens d e he (i q) = q := by
  classical
  apply Subtype.ext
  by_cases hq : (i q) ∈ Set.range d
  · simp only [sourcePackageLens, dif_pos hq]
    have hw : d (Classical.choose hq) = i q := Classical.choose_spec hq
    have hfix : e (d (Classical.choose hq)) = d (Classical.choose hq) := by
      rw [hw]
      exact q.property
    exact (hc (Classical.choose hq) hfix).trans hw
  · simp only [sourcePackageLens, dif_neg hq]
    exact q.property

/-- Complete deterministic characterization. The factor is supplied explicitly
    on every point, including points outside the image of the evolution. -/
theorem exactPresentation_iff_descent_fixed_return {d e : α → α}
    (he : Idempotent e) : ExactEmpiricalPresentation d e ↔
      DescendsThrough d e ∧ FixedReturnCompatible d e := by
  constructor
  · intro h
    refine ⟨exactPresentation_implies_descent h, ?_⟩
    rcases h with ⟨f, j, hsection, hrep⟩
    have hfixed (z : α) : j (f (e z)) = e z := by
      rw [← hrep z, hsection]
    intro x hx
    calc
      e x = j (f (d x)) := (hrep x).symm
      _ = j (f (e (d x))) := by rw [hx]
      _ = e (d x) := hfixed (d x)
      _ = d x := hx
  · rintro ⟨hd, hc⟩
    refine ⟨sourcePackageLens d e he, i,
      sourcePackageLens_section d e he hc, ?_⟩
    intro x
    rw [sourcePackageLens_after_dynamics d e he hd]
    rfl

/-- Once the evolution is itself an idempotent projection, compatibility is
    necessary as well as sufficient. Finiteness alone cannot replace it. -/
theorem exactPresentation_iff_compatible {d e : α → α}
    (hd : Idempotent d) (he : Idempotent e) :
    ExactEmpiricalPresentation d e ↔ ∀ x, e (d x) = e x := by
  constructor
  · intro h x
    rcases h with ⟨f, j, _, hrep⟩
    rw [← hrep (d x), hd x, hrep x]
  · exact exactPresentation_of_compatible he

/-- Reversible dynamics can be skipped by choosing a genuine return time. -/
theorem exactPresentation_at_identity {d e : α → α} (he : Idempotent e)
    (hd : ∀ x, d x = x) : ExactEmpiricalPresentation d e := by
  apply exactPresentation_of_compatible he
  intro x
  rw [hd x]

end SPT
