import MemoryMonoid.HeightPeriod

universe u v w

namespace MemoryMonoid

/-- Cardinality of the reached image of a finite transformation. -/
def transformationRank
    {α : Type u}
    [Fintype α]
    [DecidableEq α]
    (L : Transformation α) : Nat :=
  (Finset.univ.image L).card

/-- Cardinality of the image of one current fiber under a fiber-preserving
transformation. -/
def fiberRank
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (L : Transformation M)
    (q : Q) : Nat :=
  ((Finset.univ.filter fun m => π m = q).image L).card

/-- A finite rank profile indexed by the reached current fibers. -/
def FiberRankProfile
    (Q : Type v) :=
  Q → Nat

/-- An abstract finite monoid action equipped with a fiber-rank function.
The two composition inequalities are the only facts needed for simultaneous
erasure.  Concrete transformation ranks satisfy them because the image of a
composite cannot exceed the image of either factor on an invariant fiber. -/
structure FiberRankMonoid
    (Action : Type u)
    (Fiber : Type v) where
  identity : Action
  comp : Action → Action → Action
  rank : Action → Fiber → Nat
  comp_rank_le_left :
    ∀ after before q, rank (comp after before) q ≤ rank after q
  comp_rank_le_right :
    ∀ after before q, rank (comp after before) q ≤ rank before q

namespace FiberRankMonoid

/-- Product of a finite list of actions. -/
def product
    {Action : Type u}
    {Fiber : Type v}
    (S : FiberRankMonoid Action Fiber) :
    List Action → Action
  | [] => S.identity
  | a :: as => S.comp a (S.product as)

/-- The product rank is no larger than the rank of any factor. -/
theorem product_rank_le_of_mem
    {Action : Type u}
    {Fiber : Type v}
    (S : FiberRankMonoid Action Fiber)
    {actions : List Action}
    {a : Action}
    (ha : a ∈ actions)
    (q : Fiber) :
    S.rank (S.product actions) q ≤ S.rank a q := by
  induction actions with
  | nil => cases ha
  | cons b bs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact S.comp_rank_le_left a (S.product bs) q
      · exact Nat.le_trans
          (S.comp_rank_le_right b (S.product bs) q)
          (ih ha)

end FiberRankMonoid

/-- Data witnessing that `minimum q` is the least achievable rank in fiber
`q`, together with one chosen minimizer per fiber. -/
structure FiberMinimumData
    {Action : Type u}
    {Fiber : Type v}
    (S : FiberRankMonoid Action Fiber)
    (fibers : List Fiber) where
  minimum : Fiber → Nat
  minimizer : Fiber → Action
  minimizer_attains : ∀ q, S.rank (minimizer q) q = minimum q
  minimum_le : ∀ q a, minimum q ≤ S.rank a q
  listed : ∀ q, q ∈ fibers

/-- The product of one chosen minimizer for every listed fiber. -/
def simultaneousMinimizer
    {Action : Type u}
    {Fiber : Type v}
    (S : FiberRankMonoid Action Fiber)
    (fibers : List Fiber)
    (D : FiberMinimumData S fibers) : Action :=
  S.product (fibers.map D.minimizer)

/-- One product attains every fiber minimum simultaneously.  Commutativity is
not required. -/
theorem simultaneousMinimizer_attains
    {Action : Type u}
    {Fiber : Type v}
    (S : FiberRankMonoid Action Fiber)
    (fibers : List Fiber)
    (D : FiberMinimumData S fibers)
    (q : Fiber) :
    S.rank (simultaneousMinimizer S fibers D) q = D.minimum q := by
  apply Nat.le_antisymm
  · have hmem : D.minimizer q ∈ fibers.map D.minimizer := by
      exact List.mem_map_of_mem (D.listed q)
    exact Nat.le_trans
      (S.product_rank_le_of_mem hmem q)
      (Nat.le_of_eq (D.minimizer_attains q))
  · exact D.minimum_le q (simultaneousMinimizer S fibers D)

/-- An optional abstract global-rank realization.  It records only the global
rank function and its independently proved coordinate-sum law; no minimum or
target equality is stored as data. -/
structure GlobalRankData
    {Action : Type u}
    {Fiber : Type v}
    (S : FiberRankMonoid Action Fiber)
    (fibers : List Fiber)
    (D : FiberMinimumData S fibers) where
  globalRank : Action → Nat
  rank_sum : ∀ a, globalRank a = (fibers.map (S.rank a)).foldl Nat.add 0

/-- Under nonempty fibers, synchronization means exactly one surviving image
point per current fiber.  The global cardinal form is supplied by MM-T4's sum
identity. -/
def FiberSynchronizing
    {Action : Type u}
    {Fiber : Type v}
    {S : FiberRankMonoid Action Fiber}
    {fibers : List Fiber}
    (D : FiberMinimumData S fibers) : Prop :=
  ∀ q, D.minimum q = 1

/-- Every admitted action preserves the fibers of `π`. -/
def FiberPreservingMonoid
    {M : Type u}
    {Q : Type v}
    (π : M → Q)
    (S : TransformationMonoid M) : Prop :=
  ∀ L, S.Mem L → ∀ x, π (L x) = π x

/-- An admitted transformation together with its monoid-membership proof. -/
abbrev AdmittedAction
    {M : Type u}
    (S : TransformationMonoid M) :=
  {L : Transformation M // S.Mem L}

/-- The concrete fiber-rank monoid of admitted fiber-preserving
transformations.  Its two contraction laws are proved from image inclusion. -/
def concreteFiberRankMonoid
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) :
    FiberRankMonoid (AdmittedAction S) Q where
  identity := ⟨Transformation.identity, S.identity_mem⟩
  comp := fun after before =>
    ⟨Transformation.comp after.1 before.1,
      S.comp_mem before.2 after.2⟩
  rank := fun L q => fiberRank π L.1 q
  comp_rank_le_left := by
    intro after before q
    unfold fiberRank
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy ⊢
    rcases hy with ⟨x, hxq, rfl⟩
    refine ⟨before.1 x, ?_, rfl⟩
    exact (hPreserve before.1 before.2 x).trans hxq
  comp_rank_le_right := by
    intro after before q
    unfold fiberRank
    let fiber := Finset.univ.filter fun m => π m = q
    have hImage :
        fiber.image (Transformation.comp after.1 before.1) =
          (fiber.image before.1).image after.1 := by
      ext y
      simp [fiber, Transformation.comp]
    rw [hImage]
    exact Finset.card_image_le

/-- Achievability predicate used to construct the least rank in one fiber. -/
def AchievableFiberRank
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (q : Q)
    (rank : Nat) : Prop :=
  ∃ L : AdmittedAction S, fiberRank π L.1 q = rank

/-- Every fiber has at least one achievable rank, witnessed by identity. -/
theorem achievableFiberRank_nonempty
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (q : Q) :
    ∃ rank, AchievableFiberRank π S q rank := by
  exact ⟨fiberRank π Transformation.identity q,
    ⟨⟨Transformation.identity, S.identity_mem⟩, rfl⟩⟩

/-- The least achievable rank in a concrete fiber. -/
noncomputable def leastFiberRank
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (q : Q) : Nat := by
  classical
  exact Nat.find (achievableFiberRank_nonempty π S q)

/-- A concrete admitted action attaining the least rank in one fiber. -/
noncomputable def leastFiberRankWitness
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (q : Q) : AdmittedAction S := by
  classical
  exact Classical.choose
    (Nat.find_spec (achievableFiberRank_nonempty π S q))

/-- The selected action attains the constructed least fiber rank. -/
theorem leastFiberRankWitness_attains
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (q : Q) :
    fiberRank π (leastFiberRankWitness π S q).1 q =
      leastFiberRank π S q := by
  classical
  exact Classical.choose_spec
    (Nat.find_spec (achievableFiberRank_nonempty π S q))

/-- The constructed fiber rank is below every admitted action rank. -/
theorem leastFiberRank_le
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (q : Q)
    (L : AdmittedAction S) :
    leastFiberRank π S q ≤ fiberRank π L.1 q := by
  classical
  exact Nat.find_min' (achievableFiberRank_nonempty π S q) ⟨L, rfl⟩

/-- Constructed coordinate minima and minimizers for all finite fibers. -/
noncomputable def concreteFiberMinimumData
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [Fintype Q]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S) :
    FiberMinimumData
      (concreteFiberRankMonoid π S hPreserve)
      Finset.univ.toList where
  minimum := leastFiberRank π S
  minimizer := leastFiberRankWitness π S
  minimizer_attains := leastFiberRankWitness_attains π S
  minimum_le := leastFiberRank_le π S
  listed := by simp

/-- The image of a fiber-preserving map is the disjoint union of its fiber
images, hence global rank is the sum of fiber ranks. -/
theorem transformationRank_eq_sum_fiberRank
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [Fintype Q]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (L : Transformation M)
    (hPreserve : ∀ x, π (L x) = π x) :
    transformationRank L = ∑ q : Q, fiberRank π L q := by
  let part : Q → Finset M := fun q =>
    (Finset.univ.filter fun m => π m = q).image L
  have hDisjoint :
      (↑(Finset.univ : Finset Q) : Set Q).PairwiseDisjoint part := by
    intro q hq r hr hne
    change Disjoint (part q) (part r)
    rw [Finset.disjoint_left]
    intro y hyq hyr
    simp only [part, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hyq hyr
    rcases hyq with ⟨xq, hxq, rfl⟩
    rcases hyr with ⟨xr, hxr, hEq⟩
    apply hne
    calc
      q = π xq := hxq.symm
      _ = π (L xq) := (hPreserve xq).symm
      _ = π (L xr) := congrArg π hEq.symm
      _ = π xr := hPreserve xr
      _ = r := hxr
  have hUnion : Finset.univ.biUnion part = Finset.univ.image L := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
      rcases Finset.mem_image.mp hyq with ⟨x, hx, hxy⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hxy⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨π x, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨x, by simp, hxy⟩
  unfold transformationRank fiberRank
  rw [← hUnion, Finset.card_biUnion hDisjoint]

/-- The least rank is positive in every reached fiber. -/
theorem leastFiberRank_pos
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hSurjective : Function.Surjective π)
    (q : Q) :
    0 < leastFiberRank π S q := by
  rw [← leastFiberRankWitness_attains π S q]
  apply Finset.card_pos.mpr
  rcases hSurjective q with ⟨x, hx⟩
  refine ⟨(leastFiberRankWitness π S q).1 x, ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, rfl⟩

/-- Full derived conclusion of the concrete MM-T4 theorem. -/
structure FiberRankSimultaneousConclusion
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [Fintype Q]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M) where
  minimum : Q → Nat
  simultaneous : AdmittedAction S
  coordinate_minimum :
    ∀ q, fiberRank π simultaneous.1 q = minimum q
  minimum_le :
    ∀ q (L : AdmittedAction S), minimum q ≤ fiberRank π L.1 q
  global_rank_sum :
    ∀ L : AdmittedAction S,
      transformationRank L.1 = ∑ q : Q, fiberRank π L.1 q
  simultaneous_global_rank :
    transformationRank simultaneous.1 = ∑ q : Q, minimum q
  global_minimum_le :
    ∀ L : AdmittedAction S,
      (∑ q : Q, minimum q) ≤ transformationRank L.1
  synchronizing_iff_global_minimum_eq_card :
    (∀ q, minimum q = 1) ↔ (∑ q : Q, minimum q) = Fintype.card Q

/-- MM-T4 for actual finite fiber-preserving transformations.  It constructs
each coordinate minimum, multiplies the chosen minimizers inside the admitted
monoid, proves the disjoint-fiber cardinality sum, and derives the global
minimum and synchronization criterion. -/
noncomputable def MM_T4_fiber_rank_vector_and_simultaneous_erasure
    {M : Type u}
    {Q : Type v}
    [Fintype M]
    [Fintype Q]
    [DecidableEq M]
    [DecidableEq Q]
    (π : M → Q)
    (S : TransformationMonoid M)
    (hPreserve : FiberPreservingMonoid π S)
    (hSurjective : Function.Surjective π) :
    FiberRankSimultaneousConclusion π S := by
  let R := concreteFiberRankMonoid π S hPreserve
  let D := concreteFiberMinimumData π S hPreserve
  let simultaneous := simultaneousMinimizer R Finset.univ.toList D
  have hCoordinate : ∀ q, R.rank simultaneous q = D.minimum q :=
    simultaneousMinimizer_attains R Finset.univ.toList D
  have hRankSum : ∀ L : AdmittedAction S,
      transformationRank L.1 = ∑ q : Q, fiberRank π L.1 q := by
    intro L
    exact transformationRank_eq_sum_fiberRank π L.1 (hPreserve L.1 L.2)
  exact {
    minimum := D.minimum
    simultaneous := simultaneous
    coordinate_minimum := hCoordinate
    minimum_le := D.minimum_le
    global_rank_sum := hRankSum
    simultaneous_global_rank := by
      rw [hRankSum simultaneous]
      apply Finset.sum_congr rfl
      intro q hq
      exact hCoordinate q
    global_minimum_le := by
      intro L
      rw [hRankSum L]
      exact Finset.sum_le_sum fun q hq => D.minimum_le q L
    synchronizing_iff_global_minimum_eq_card := by
      have hPositive : ∀ q : Q, 1 ≤ D.minimum q := by
        intro q
        exact leastFiberRank_pos π S hSurjective q
      rw [Fintype.card_eq_sum_ones]
      constructor
      · intro hSync
        exact Finset.sum_congr rfl fun q hq => hSync q
      · intro hSum
        have hEach := (Finset.sum_eq_sum_iff_of_le
          (fun q hq => hPositive q)).mp hSum.symm
        intro q
        exact (hEach q (Finset.mem_univ q)).symm
  }

end MemoryMonoid
