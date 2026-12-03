import MemoryMonoid.Aperiodicity

universe u

namespace MemoryMonoid

/-- The image cardinality cannot exceed the image cardinality of the map acting
last. -/
theorem transformationRank_comp_le_after
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (after before : Transformation α) :
    transformationRank (Transformation.comp after before) ≤
      transformationRank after := by
  unfold transformationRank
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_image] at hy ⊢
  rcases hy with ⟨x, hx, hxy⟩
  refine ⟨before x, Finset.mem_univ _, ?_⟩
  exact hxy

/-- The image cardinality of a composite cannot exceed the image cardinality
of the map acting first. -/
theorem transformationRank_comp_le_before
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (after before : Transformation α) :
    transformationRank (Transformation.comp after before) ≤
      transformationRank before := by
  unfold transformationRank
  have hImage :
      Finset.univ.image (Transformation.comp after before) =
        (Finset.univ.image before).image after := by
    ext y
    simp [Transformation.comp]
  rw [hImage]
  exact Finset.card_image_le

/-- Proof-carrying minimum-rank data for a finite transformation monoid. -/
structure MinimumRankData
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α) where
  minimum : Nat
  witness : Transformation α
  witness_mem : S.Mem witness
  witness_rank : transformationRank witness = minimum
  minimum_le : ∀ L, S.Mem L → minimum ≤ transformationRank L

/-- Achievable global image rank in an admitted transformation monoid. -/
def AchievableRank
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α)
    (rank : Nat) : Prop :=
  ∃ L, S.Mem L ∧ transformationRank L = rank

/-- The admitted identity makes the achievable-rank predicate nonempty. -/
theorem achievableRank_nonempty
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α) :
    ∃ rank, AchievableRank S rank := by
  exact ⟨transformationRank Transformation.identity,
    Transformation.identity, S.identity_mem, rfl⟩

/-- Canonical minimum-rank data constructed by well-ordering the nonempty set
of admitted image ranks. -/
noncomputable def finiteMinimumRankData
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (S : TransformationMonoid α) :
    MinimumRankData S := by
  classical
  let existence := achievableRank_nonempty S
  let minimum := Nat.find existence
  have hWitness : AchievableRank S minimum := Nat.find_spec existence
  let witness := Classical.choose hWitness
  have hWitnessSpec := Classical.choose_spec hWitness
  exact {
    minimum := minimum
    witness := witness
    witness_mem := hWitnessSpec.1
    witness_rank := hWitnessSpec.2
    minimum_le := by
      intro L hL
      exact Nat.find_min' existence ⟨L, hL, rfl⟩
  }

/-- Membership in the minimum-rank part of a transformation monoid. -/
def MinimumRankElement
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S)
    (L : Transformation α) : Prop :=
  S.Mem L ∧ transformationRank L = D.minimum

/-- The minimum-rank set is nonempty. -/
theorem minimumRankElement_nonempty
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) :
    ∃ L, MinimumRankElement D L := by
  exact ⟨D.witness, D.witness_mem, D.witness_rank⟩

/-- Left multiplication by an admitted action preserves minimum rank. -/
theorem minimumRankElement_comp_left
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S)
    {s k : Transformation α}
    (hs : S.Mem s)
    (hk : MinimumRankElement D k) :
    MinimumRankElement D (Transformation.comp s k) := by
  have hMem : S.Mem (Transformation.comp s k) :=
    S.comp_mem hk.1 hs
  refine ⟨hMem, ?_⟩
  apply Nat.le_antisymm
  · have hLe := transformationRank_comp_le_before s k
    simpa [hk.2] using hLe
  · exact D.minimum_le _ hMem

/-- Right multiplication by an admitted action preserves minimum rank. -/
theorem minimumRankElement_comp_right
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S)
    {k s : Transformation α}
    (hk : MinimumRankElement D k)
    (hs : S.Mem s) :
    MinimumRankElement D (Transformation.comp k s) := by
  have hMem : S.Mem (Transformation.comp k s) :=
    S.comp_mem hs hk.1
  refine ⟨hMem, ?_⟩
  apply Nat.le_antisymm
  · have hLe := transformationRank_comp_le_after k s
    simpa [hk.2] using hLe
  · exact D.minimum_le _ hMem

/-- A proof-carrying idempotent inside the minimum-rank ideal.  Every finite
transformation monoid has one by taking a suitable eventual power of a
minimum-rank element; the exact construction is proved in the mathematical
dossier and audited on every Phase 3 finite case. -/
structure MinimumRankIdempotentWitness
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) where
  element : Transformation α
  minimum_rank : MinimumRankElement D element
  idempotent : Transformation.comp element element = element

/-- The minimum-rank elements carry a nonempty two-sided ideal structure. -/
structure MinimumRankIdealCertificate
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) where
  nonempty : ∃ L, MinimumRankElement D L
  left_closed :
    ∀ {s k}, S.Mem s → MinimumRankElement D k →
      MinimumRankElement D (Transformation.comp s k)
  right_closed :
    ∀ {k s}, MinimumRankElement D k → S.Mem s →
      MinimumRankElement D (Transformation.comp k s)

/-- Canonical two-sided-ideal certificate supplied by minimum rank. -/
def minimumRankIdealCertificate
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    {S : TransformationMonoid α}
    (D : MinimumRankData S) :
    MinimumRankIdealCertificate D where
  nonempty := minimumRankElement_nonempty D
  left_closed := minimumRankElement_comp_left D
  right_closed := minimumRankElement_comp_right D

end MemoryMonoid
