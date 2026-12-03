import SixBirdsNeedles.XiCore.HilbertKernelXi

/-! A tagged union of two XI families has a common subunit fraction exactly
when each component has one. Taking the maximum of the two fractions pays
the apparent common constant; the tagged union adds no cross-family law. -/
noncomputable section
namespace SixBirdsNeedles.XiCore

variable {I J : Type*} {E F : Sum I J → Type*}
  [∀ k, NormedAddCommGroup (E k)]
  [∀ k, InnerProductSpace ℝ (E k)]
  [∀ k, CompleteSpace (E k)]
  [∀ k, NormedAddCommGroup (F k)]
  [∀ k, InnerProductSpace ℝ (F k)]

/-- An uncoupled tagged union of two families does not create a new strong
closure law: its single uniform `q<1` exists iff both component fractions
exist. The converse chooses their maximum. -/
theorem subunitKernelXiFamily_sum_iff
    (acceptedLeft : I → Prop) (acceptedRight : J → Prop)
    (L : ∀ k, E k →L[ℝ] F k) (state : ∀ k, E k) :
    SubunitKernelXiFamily (Sum.elim acceptedLeft acceptedRight) L state ↔
      SubunitKernelXiFamily acceptedLeft (fun i => L (.inl i)) (fun i => state (.inl i)) ∧
      SubunitKernelXiFamily acceptedRight (fun j => L (.inr j)) (fun j => state (.inr j)) := by
  constructor
  · rintro ⟨q, hq0, hq1, hgap⟩
    constructor
    · refine ⟨q, hq0, hq1, ?_⟩
      intro i hi
      exact hgap (.inl i) hi
    · refine ⟨q, hq0, hq1, ?_⟩
      intro j hj
      exact hgap (.inr j) hj
  · rintro ⟨⟨q₁, hq₁0, hq₁1, hgap₁⟩, ⟨q₂, hq₂0, hq₂1, hgap₂⟩⟩
    refine ⟨max q₁ q₂, le_trans hq₁0 (le_max_left _ _),
      max_lt hq₁1 hq₂1, ?_⟩
    intro k hk
    cases k with
    | inl i =>
        exact (hgap₁ i hk).trans
          (mul_le_mul_of_nonneg_right (le_max_left q₁ q₂) (sq_nonneg _))
    | inr j =>
        exact (hgap₂ j hk).trans
          (mul_le_mul_of_nonneg_right (le_max_right q₁ q₂) (sq_nonneg _))

/-- Even with the same probe, the subunit property of one realized state
does not transfer to another state without a relation between them. -/
theorem subunitKernelXiFamily_no_state_transfer :
    ∃ L : ℝ →L[ℝ] ℝ, ∃ v w : ℝ,
      SubunitKernelXiFamily (fun _ : Unit => True) (fun _ => L) (fun _ => v) ∧
      ¬ SubunitKernelXiFamily (fun _ : Unit => True) (fun _ => L) (fun _ => w) := by
  refine ⟨0, 0, 1, ?_, ?_⟩
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    intro _ _
    simp
  · rintro ⟨q, _, hq, hgap⟩
    exact (nonzero_native_blind_forbids_subunit (0 : ℝ →L[ℝ] ℝ) 1
      (by simp) (by norm_num) q hq) (hgap () trivial)

end SixBirdsNeedles.XiCore
