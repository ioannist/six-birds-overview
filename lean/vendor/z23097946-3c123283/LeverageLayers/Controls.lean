import LeverageLayers.Interface
import LeverageLayers.Certificate
namespace LeverageLayers
/-- L1-D8a: controls are on an observation, not the faithful translation. -/
def BooleanControlPair {Z O : Type} (q : Z → O) (c : Z → Bool) (zp zm : Z) : Prop :=
  q zp = q zm ∧ c zp = true ∧ c zm = false

/-- L1-D8b: the ordered-field structure is used by the quantitative theorem. -/
def QuantityControlPair {Z O K : Type} (q : Z → O) (s : Z → K) (zp zm : Z) : Prop :=
  q zp = q zm ∧ s zp ≠ s zm

/-- L1-T2, with the imported image-relative notion. -/
theorem controls_force_distinctions {Z O : Type} (q : Z → O) (c : Z → Bool)
    (zp zm : Z) (hp : c zp = true) (hm : c zm = false) (hq : q zp = q zm) :
    ¬LessMore.FactorsThrough q c := by
  apply (information_iff_not_factors q c).mp
  refine ⟨zp, zm, hq, ?_⟩
  simp [hp, hm]

/-- L1-T3, lower bound. -/
theorem half_gap {Z O K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : Z → O) (s : Z → K) (zp zm : Z) (hq : q zp = q zm) (f : O → K) :
    |s zp - s zm| / 2 ≤ max |s zp - f (q zp)| |s zm - f (q zm)| := by
  rw [← hq]
  have h := abs_add_le (s zp - f (q zp)) (f (q zp) - s zm)
  rw [sub_add_sub_cancel, abs_sub_comm (f (q zp)) (s zm)] at h
  have h₁ := le_max_left |s zp - f (q zp)| |s zm - f (q zp)|
  have h₂ := le_max_right |s zp - f (q zp)| |s zm - f (q zp)|
  linarith

/-- L1-T3, attainment at the midpoint, for any map taking that value. -/
theorem half_gap_midpoint {Z O K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : Z → O) (s : Z → K) (zp zm : Z) (hq : q zp = q zm) (f : O → K)
    (hf : f (q zp) = (s zp + s zm) / 2) :
    max |s zp - f (q zp)| |s zm - f (q zm)| = |s zp - s zm| / 2 := by
  rw [← hq, hf]
  have h₁ : s zp - (s zp + s zm) / 2 = (s zp - s zm) / 2 := by ring
  have h₂ : s zm - (s zp + s zm) / 2 = -(s zp - s zm) / 2 := by ring
  rw [h₁, h₂, abs_div, abs_div, abs_neg]
  norm_num

theorem half_gap_attained {Z O K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : Z → O) (s : Z → K) (zp zm : Z) (hq : q zp = q zm) :
    ∃ f : O → K, max |s zp - f (q zp)| |s zm - f (q zm)| = |s zp - s zm| / 2 :=
  ⟨fun _ => (s zp + s zm) / 2, half_gap_midpoint q s zp zm hq (fun _ => (s zp + s zm) / 2) rfl⟩
/-- Exact rational instance: the two values 0 and 2 share an observation; midpoint 1 is optimal. -/
theorem half_gap_rational :
    (∀ f : Unit → ℚ, (1 : ℚ) ≤ max |0 - f ()| |2 - f ()|) ∧
    max |(0 : ℚ) - 1| |2 - 1| = 1 := by
  constructor
  · intro f
    simpa using half_gap (fun _ : Bool => ()) (fun b : Bool => if b then (2 : ℚ) else 0)
      false true rfl f
  · norm_num

/-- D8(c): an enlarged domain includes the original domain and breaks applicability. -/
def EnlargedDomainControl {X : Type} {S R : X → Prop} (c : Certificate S R)
    (S' : X → Prop) : Prop :=
  (∀ x, S x → S' x) ∧ ∃ x, S' x ∧ ¬c.H (c.e x)

theorem EnlargedDomainControl.not_applicable {X : Type} {S R S' : X → Prop}
    {c : Certificate S R} (h : EnlargedDomainControl c S') :
    ¬∀ x, S' x → c.H (c.e x) := by
  obtain ⟨x, hx, hn⟩ := h.2
  exact fun ha => hn (ha x hx)

def singletonControlCertificate : Certificate (fun n : ℕ => n = 0) (fun n => n = 0) where
  A := ℕ
  e := id
  H := fun n => n ≤ 0
  G := fun n => n = 0
  applicable := by intro n h; dsimp; omega
  law := by intro n h; omega
  returns := fun _ _ => id

theorem enlarged_domain_instance :
    EnlargedDomainControl singletonControlCertificate (fun n => n ≤ 1) :=
  ⟨by intro n h; omega, 1, by decide, by change ¬(1 : ℕ) ≤ 0; decide⟩
end LeverageLayers
