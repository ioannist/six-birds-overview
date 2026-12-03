import SPT.FiniteKL

namespace SPT

open InformationTheory
universe u v
variable {A : Type u} {B : Type v}

/-- Lift a law through a common conditional profile on the actual readout
    fibers. The same profile must be used for BOTH compared laws. -/
def conditionalLift (r : B → A) (k : B → ℝ) (p : A → ℝ) : B → ℝ :=
  fun b => p (r b) * k b

/-- Fiber normalization derives the true pushed-forward law for every input. -/
theorem conditionalLift_push [Fintype B] [DecidableEq A]
    (r : B → A) (k : B → ℝ) (hk : ∀ a, finitePush r k a = 1) (p : A → ℝ) :
    finitePush r (conditionalLift r k p) = p := by
  funext a
  have ht (b : B) :
      (if r b = a then conditionalLift r k p b else 0) =
        p a * (if r b = a then k b else 0) := by
    by_cases hb : r b = a <;> simp [conditionalLift,hb]
  simp only [finitePush,Finset.sum_filter,ht,← Finset.mul_sum]
  have hh := hk a
  simp only [finitePush,Finset.sum_filter] at hh
  rw [hh,mul_one]

theorem conditionalLift_nonneg (r : B → A) (k : B → ℝ) (p : A → ℝ)
    (hk : ∀ b, 0 ≤ k b) (hp : ∀ a, 0 ≤ p a) (b : B) :
    0 ≤ conditionalLift r k p b := mul_nonneg (hp _) (hk _)

theorem conditionalLift_total [Fintype A] [Fintype B] [DecidableEq A]
    (r : B → A) (k : B → ℝ) (hk : ∀ a, finitePush r k a = 1) (p : A → ℝ) :
    (∑ b, conditionalLift r k p b) = ∑ a, p a := by
  rw [← finitePush_total r,conditionalLift_push r k hk]

/-- A normalized fiber has an actual nonzero profile entry. Thus no positive
    source singularity disappears into an empty or zero-weight target fiber. -/
theorem normalized_fiber_has_nonzero [Fintype B] [DecidableEq A]
    (r : B → A) (k : B → ℝ) (hk : ∀ a, finitePush r k a = 1) (a : A) :
    ∃ b, r b = a ∧ k b ≠ 0 := by
  classical
  by_contra hn
  have hz : finitePush r k a = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    by_contra hkb
    exact hn ⟨b,(Finset.mem_filter.mp hb).2,hkb⟩
  have hh := hk a
  rw [hz] at hh
  norm_num at hh

/-- Absolute continuity is preserved AND reflected by an actual normalized
    common-profile lift; zero profile entries are permitted. -/
theorem conditionalLift_supported_iff [Fintype B] [DecidableEq A]
    (r : B → A) (k : B → ℝ) (hk : ∀ a, finitePush r k a = 1) (p q : A → ℝ) :
    SupportedBy (conditionalLift r k p) (conditionalLift r k q) ↔ SupportedBy p q := by
  constructor
  · intro hs a hq
    obtain ⟨b,hb,hkb⟩ := normalized_fiber_has_nonzero r k hk a
    have hh := hs b (by simp [conditionalLift,hb,hq])
    simpa [conditionalLift,hb,hkb] using hh
  · intro hs b hb
    rcases mul_eq_zero.mp hb with hq | hk0
    · simp [conditionalLift,hs _ hq]
    · simp [conditionalLift,hk0]

/-- Complete extended KL is preserved by a normalized common conditional
    profile, including every singular case. Probability applications require
    nonnegative source laws and profile; the stronger identity is algebraic. -/
theorem finiteKL_conditionalLift [Fintype A] [Fintype B] [DecidableEq A]
    (r : B → A) (k : B → ℝ) (hk : ∀ a, finitePush r k a = 1) (p q : A → ℝ) :
    finiteKL (conditionalLift r k p) (conditionalLift r k q) = finiteKL p q := by
  classical
  by_cases hs : SupportedBy p q
  · have ht (b : B) :
        conditionalLift r k q b * klFun (conditionalLift r k p b / conditionalLift r k q b) =
          conditionalLift r k (fun a => q a * klFun (p a / q a)) b := by
      by_cases hb : k b = 0
      · simp [conditionalLift,hb]
      · simp only [conditionalLift,mul_div_mul_right _ _ hb]
        ring
    have hl := (conditionalLift_supported_iff r k hk p q).mpr hs
    simp only [finiteKL,if_pos hs,if_pos hl,ht]
    rw [conditionalLift_total r k hk]
  · have hl : ¬ SupportedBy (conditionalLift r k p) (conditionalLift r k q) := by
      intro hh
      exact hs ((conditionalLift_supported_iff r k hk p q).mp hh)
    rw [finiteKL_of_not_supported hs,finiteKL_of_not_supported hl]

end SPT
