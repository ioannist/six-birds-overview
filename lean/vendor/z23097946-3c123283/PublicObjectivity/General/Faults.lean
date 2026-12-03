import PublicObjectivity.General.Access

namespace PublicObjectivity.General

universe u v w x y

/-- D4-T1.1: retain precisely the public occurrences outside the erased
source groups. -/
noncomputable def surviving {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (failed : Finset G) :
    PublicTestSet D := by
  classical
  exact ⟨F.tests.filter (fun t => group t ∉ failed)⟩

/-- D4-T1.1: robustness quantifies over every prospectively allowed group
failure set. -/
def RobustIdentifiable {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) : Prop :=
  ∀ Φ : Finset G, scope.allowed Φ → Identifiable (surviving F group Φ) p

/-- D4-T1.1: robust identifiability is exactly the existence of a
surviving group separator for every target-different pair and allowed loss. -/
theorem T1_1_robust_iff_surviving_separator {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) :
    RobustIdentifiable F group p scope ↔
      ∀ a b : W, p a ≠ p b → ∀ Φ : Finset G,
        scope.allowed Φ → ¬ GSep F group a b ⊆ Φ := by
  classical
  constructor
  · intro h a b hp Φ hΦ hsubset
    apply hp (h Φ hΦ a b ?_)
    intro t ht
    have hmem := Finset.mem_filter.mp ht
    by_contra hne
    have hsep : t ∈ TSep F a b := Finset.mem_filter.mpr ⟨hmem.1, hne⟩
    exact hmem.2 (hsubset (Finset.mem_image.mpr ⟨t, hsep, rfl⟩))
  · intro h Φ hΦ a b hker
    by_contra hp
    have hnot := h a b hp Φ hΦ
    apply hnot
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨t, ht, rfl⟩
    have htF := Finset.mem_filter.mp ht
    by_contra hnotΦ
    exact htF.2 (hker t (Finset.mem_filter.mpr ⟨htF.1, hnotΦ⟩))

/-- D4-T1.2: the cardinal failure scope consists of all group sets of
size at most `b`. -/
def cardinalScope (G : Type*) [DecidableEq G] (b : ℕ) : FailureScope G where
  allowed Φ := Φ.card ≤ b

private theorem group_coord_ne_iff_sep {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) (γ : G) :
    codeword F group a γ ≠ codeword F group b γ ↔
      γ ∈ GSep F group a b := by
  classical
  constructor
  · intro h
    by_contra hnot
    apply h
    funext t
    by_contra hne
    have hsep : t.1 ∈ TSep F a b :=
      Finset.mem_filter.mpr ⟨t.2.1, hne⟩
    exact hnot (Finset.mem_image.mpr ⟨t.1, hsep, t.2.2⟩)
  · intro hγ heq
    rcases Finset.mem_image.mp hγ with ⟨t, ht, htg⟩
    have hvalue : D.measurand t a = D.measurand t b := by
      simpa only [codeword] using congrFun heq
        (⟨t, (Finset.mem_filter.mp ht).1, htg⟩ :
          {s : Test // s ∈ F.tests ∧ group s = γ})
    exact (Finset.mem_filter.mp ht).2 hvalue

/-- D4-T1.2: group Hamming distance is the number of distinct separating
source groups, even when several tests share a group. -/
theorem T1_2_groupDistance_eq_GSep_card {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) :
    groupDistance F group a b = (GSep F group a b).card := by
  classical
  change (Finset.univ.filter (fun γ : G =>
    codeword F group a γ ≠ codeword F group b γ)).card = _
  congr 1
  ext γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact group_coord_ne_iff_sep F group a b γ

/-- D4-T1.2: a lower bound on target distance is equivalent to that bound
on every target-different pair. -/
theorem T1_2_le_targetDistance_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (k : ℕ∞) :
    k ≤ targetDistance F group p ↔
      ∀ a b : W, p a ≠ p b → k ≤ groupDistance F group a b := by
  constructor
  · intro h a b hab
    exact h.trans (sInf_le (show (groupDistance F group a b : ℕ∞) ∈
      {d : ℕ∞ | ∃ x y : W, p x ≠ p y ∧ d = groupDistance F group x y}
      from ⟨a, b, hab, rfl⟩))
  · intro h
    apply le_sInf
    rintro d ⟨a, b, hab, rfl⟩
    exact h a b hab

/-- D4-T1.2: robust erasure identifiability, group separator count, and
target-distance threshold are equivalent for the cardinal failure scope. -/
theorem T1_2_cardinal_robust_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    RobustIdentifiable F group p (cardinalScope G b) ↔
      (∀ a c : W, p a ≠ p c → b + 1 ≤ (GSep F group a c).card) := by
  rw [T1_1_robust_iff_surviving_separator]
  constructor
  · intro h a c hac
    by_contra hlt
    have hcard : (GSep F group a c).card ≤ b := by omega
    exact h a c hac (GSep F group a c) hcard Finset.Subset.rfl
  · intro h a c hac Φ hΦ hsub
    change Φ.card ≤ b at hΦ
    have hle := Finset.card_le_card hsub
    have hmin := h a c hac
    omega

/-- D4-T1.2: the cardinal erasure condition is precisely the lower bound
`b + 1` on D4's `ℕ∞` target distance. -/
theorem T1_2_robust_iff_targetDistance {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    RobustIdentifiable F group p (cardinalScope G b) ↔
      (b + 1 : ℕ∞) ≤ targetDistance F group p := by
  rw [T1_2_cardinal_robust_iff, T1_2_le_targetDistance_iff]
  simp only [T1_2_groupDistance_eq_GSep_card]
  exact forall_congr' (fun a => forall_congr' (fun c =>
    imp_congr_right (fun _ => by exact_mod_cast Iff.rfl)))

end PublicObjectivity.General
