import SixBirdsSAU.Framework.TraceBoundary

/-! Structural hiddenness of an actual earliest promoted source. It is
derived from the original checked-edge semantics, without a supplied Hidden
field or a mathematical non-descent conclusion. -/
namespace SixBirdsSAU.Framework.TraceBoundary

theorem promoted_root_hidden {n : Nat} {F : NativeLowerProfile.Profile} {IB : Instrument}
    (data : Data n F IB) {Γ : NativeLowerProfile.Scope F} (scope : Scope data Γ)
    (node : Fin n) (promoted : data.promoted node = true)
    (root : ∀ parent, ¬ data.edge parent node) : Hidden data scope node := by
  refine ⟨promoted, ?_⟩
  rintro (lower | ⟨step, _, target, checked⟩)
  · rw [promoted] at lower
    cases lower
  · apply root step.source
    simpa only [target] using checked.1

theorem earliest_promoted_hidden {n : Nat} {F : NativeLowerProfile.Profile} {IB : Instrument}
    (data : Data (n + 1) F IB) {Γ : NativeLowerProfile.Scope F} (scope : Scope data Γ)
    (promoted : data.promoted 0 = true) : Hidden data scope 0 := by
  apply promoted_root_hidden data scope 0 promoted
  intro parent edge
  exact Nat.not_lt_zero _ (data.earlier edge)

end SixBirdsSAU.Framework.TraceBoundary
