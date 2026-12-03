import LeverageLayers.DualCertificate
import LeverageLayers.Certificate
namespace LeverageLayers.Chessboard
open Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- Row-major full-board square numbering r*8+c. -/
abbrev Square := Fin 64
abbrev RemainingSquare := Fin 62
abbrev Placement := Fin 108
abbrev FullPlacement := Fin 112

def remainingNumber (s : RemainingSquare) : ℕ := s.val + 1

def fullEndpoints (e : ℕ) : ℕ × ℕ :=
  if e < 56 then ((e / 7) * 8 + e % 7, (e / 7) * 8 + e % 7 + 1)
  else (e - 56, e - 56 + 8)

/-- Remove horizontal placements 0,55 and vertical placements 56,111. -/
def placementNumber (e : Placement) : ℕ := if e.val < 54 then e.val + 1 else e.val + 3

def endpoints (e : Placement) : ℕ × ℕ := fullEndpoints (placementNumber e)

def Legal (a b : ℕ) : Prop :=
  0 < a ∧ b < 63 ∧ a < b ∧
    ((a / 8 = b / 8 ∧ b = a + 1) ∨ b = a + 8)

instance (a b : ℕ) : Decidable (Legal a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The encoding contains every legal placement once; it is not just an arbitrary 108-edge subset. -/
theorem placements_legal : ∀ e, Legal (endpoints e).1 (endpoints e).2 := by decide +kernel

theorem placements_injective : Function.Injective endpoints := by decide +kernel

theorem placements_complete : ∀ a b : Fin 64, Legal a.val b.val →
    ∃ e : Placement, endpoints e = (a.val, b.val) := by decide +kernel

theorem squares_exact : ∀ a : Fin 64, a.val ≠ 0 ∧ a.val ≠ 63 ↔
    ∃ s : RemainingSquare, remainingNumber s = a.val := by decide +kernel

theorem sizes : Fintype.card RemainingSquare = 62 ∧ Fintype.card Placement = 108 := by decide

def incidence : Matrix RemainingSquare Placement ℚ := fun s e =>
  if remainingNumber s = (endpoints e).1 ∨ remainingNumber s = (endpoints e).2 then 1 else 0

def χ (s : RemainingSquare) : ℚ := (-1)^((remainingNumber s)/8 + (remainingNumber s)%8)

/-- Explicit 62×108 computation, checked by Lean's kernel. -/
theorem colouring_annihilates : incidence.transpose.mulVec χ = 0 := by decide +kernel

theorem colouring_sum : χ ⬝ᵥ (fun _ => 1) = -2 := by decide +kernel

theorem no_solution : ¬∃ w, incidence.mulVec w = fun _ => 1 := by
  apply dual_certificate_no_solution incidence χ colouring_annihilates
  rw [colouring_sum]
  norm_num

theorem no_binary_solution : ¬∃ w, (∀ e, w e = 0 ∨ w e = 1) ∧
    incidence.mulVec w = fun _ => 1 := by
  apply dual_certificate_no_binary_solution incidence χ colouring_annihilates
  rw [colouring_sum]
  norm_num

/-- Tiling encoded as the exact-cover condition: exactly one selected placement per square. -/
def Tileable : Prop := ∃ chosen : Placement → Bool,
  ∀ s : RemainingSquare, (∑ e, if chosen e && decide
    (remainingNumber s = (endpoints e).1 ∨ remainingNumber s = (endpoints e).2)
    then (1 : ℕ) else 0) = 1

theorem binary_translation : Tileable ↔ ∃ w : Placement → ℚ,
    (∀ e, w e = 0 ∨ w e = 1) ∧ incidence.mulVec w = fun _ => 1 := by
  classical
  constructor
  · rintro ⟨chosen, h⟩
    refine ⟨fun e => if chosen e then 1 else 0, fun e => ?_, ?_⟩
    · cases chosen e <;> simp
    · ext s
      have hs := congrArg (fun n : ℕ => (n : ℚ)) (h s)
      push_cast at hs
      simpa [incidence, Matrix.mulVec, dotProduct, Bool.and_eq_true,
        ite_and, mul_ite, ite_mul] using hs
  · rintro ⟨w, hw, heq⟩
    refine ⟨fun e => decide (w e = 1), ?_⟩
    intro s
    have hs := congrFun heq s
    have ident (e : Placement) :
        (if decide (w e = 1) && decide (remainingNumber s = (endpoints e).1 ∨ remainingNumber s = (endpoints e).2)
          then (1 : ℚ) else 0) = incidence s e * w e := by
      rcases hw e with h | h <;> simp [h, incidence]
    have hc : ((∑ e, if decide (w e = 1) && decide
        (remainingNumber s = (endpoints e).1 ∨ remainingNumber s = (endpoints e).2)
        then (1 : ℕ) else 0) : ℚ) = 1 := by
      push_cast
      simpa only [ident, Matrix.mulVec, dotProduct] using hs
    exact_mod_cast hc

theorem not_tileable : ¬Tileable := fun h => no_binary_solution (binary_translation.mp h)

/-- A concrete L1-D1 translation from non-tileability to binary infeasibility. -/
def translation : Translation Unit where
  P := fun _ => ¬Tileable
  Y := Unit
  τ := id
  Q := fun _ => ¬∃ w : Placement → ℚ, (∀ e, w e = 0 ∨ w e = 1) ∧
    incidence.mulVec w = fun _ => 1
  faithful := fun _ => not_congr binary_translation

/-- The certificate law is the general dual-weight identity, not the target predicate. -/
def certificate : ClosureCertificate translation (fun _ => True) where
  A := RemainingSquare → ℚ
  e := fun _ => χ
  H := fun c => incidence.transpose.mulVec c = 0
  G := fun c => ∀ w, incidence.mulVec w = (fun _ => 1) → c ⬝ᵥ (fun _ => 1) = 0
  applicable := fun _ _ => colouring_annihilates
  law := fun c hc w hw => dual_vanishes_on_solution incidence _ c hc w hw
  returns := by
    intro x hx hg ⟨w, _, hw⟩
    have h := hg w hw
    rw [colouring_sum] at h
    norm_num at h

namespace Full

/-- Full-board legality allows both previously removed corners. -/
def Legal (a b : ℕ) : Prop := a < b ∧ b < 64 ∧
  ((a / 8 = b / 8 ∧ b = a + 1) ∨ b = a + 8)
instance (a b : ℕ) : Decidable (Legal a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def endpoints (e : FullPlacement) : ℕ × ℕ := fullEndpoints e.val

theorem sizes : Fintype.card Square = 64 ∧ Fintype.card FullPlacement = 112 := by decide

theorem placements_legal : ∀ e, Legal (endpoints e).1 (endpoints e).2 := by decide +kernel

theorem placements_injective : Function.Injective endpoints := by decide +kernel

theorem placements_complete : ∀ a b : Square, Legal a.val b.val →
    ∃ e : FullPlacement, endpoints e = (a.val, b.val) := by decide +kernel

def incidence : Matrix Square FullPlacement ℚ := fun s e =>
  if s.val = (fullEndpoints e.val).1 ∨ s.val = (fullEndpoints e.val).2 then 1 else 0

def χ (s : Square) : ℚ := (-1)^(s.val/8 + s.val%8)
def tiling (e : FullPlacement) : ℚ := if e.val < 56 ∧ e.val % 7 % 2 = 0 then 1 else 0

theorem colouring_annihilates : incidence.transpose.mulVec χ = 0 := by decide +kernel
theorem colouring_sum : χ ⬝ᵥ (fun _ => 1) = 0 := by decide +kernel
theorem tiling_binary : ∀ e, tiling e = 0 ∨ tiling e = 1 := by decide +kernel
theorem tiling_solution : incidence.mulVec tiling = fun _ => 1 := by decide +kernel

/-- FS9: a nontrivial annihilating colouring with zero total, and an explicit full-board tiling. -/
theorem fs9 : incidence.transpose.mulVec χ = 0 ∧ χ ⬝ᵥ (fun _ => 1) = 0 ∧
    ∃ w, (∀ e, w e = 0 ∨ w e = 1) ∧ incidence.mulVec w = fun _ => 1 :=
  ⟨colouring_annihilates, colouring_sum, tiling, tiling_binary, tiling_solution⟩
end Full
end LeverageLayers.Chessboard
