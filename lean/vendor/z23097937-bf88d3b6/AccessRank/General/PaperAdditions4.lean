import AccessRank.General.PaperAdditions3
import AccessRank.General.PaperAdditions
import Mathlib.Tactic

noncomputable section

namespace AccessRank.General

open Classical
universe u v w

section CoverLocalSystem
variable {P : Type u} [PartialOrder P] {I : Type v} [LinearOrder I] [Fintype I]
    {V : P → Type w} [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)]
    (C : FiniteCover P I) (S : StatePresheaf V) (n : ℕ)

/-- Coordinate identifications of the rank-`n` vertex spaces and the actual
overlap restriction isomorphisms. The two equations bind the isomorphisms
to the given presheaf; their linear maps are not independent replacements. -/
structure CoverRestrictionIsos where
  vertex : ∀ i, V (C.piece i) ≃ₗ[ℚ] (Fin n → ℚ)
  left : ∀ e : C.PairIndex, V (C.piece e.1.1) ≃ₗ[ℚ] V (C.overlap e)
  right : ∀ e : C.PairIndex, V (C.piece e.1.2) ≃ₗ[ℚ] V (C.overlap e)
  left_res : ∀ e, (left e).toLinearMap = S.res (C.overlap_left e)
  right_res : ∀ e, (right e).toLinearMap = S.res (C.overlap_right e)

/-- One edge per declared overlap, directed from the larger index to the
smaller index. In particular, the graph defect has the cover's sign order. -/
def overlapGraph : OrientedGraph I C.PairIndex where
  source e := e.1.2
  target e := e.1.1

namespace CoverRestrictionIsos
variable {C S n} (D : CoverRestrictionIsos C S n)

/-- Transport is the right restriction followed by the inverse left
restriction, expressed in the chosen vertex coordinates. -/
def localSystem : GraphLocalSystem (overlapGraph C) n where
  transport e := (((D.vertex e.1.2).symm.trans (D.right e)).trans
    (D.left e).symm).trans (D.vertex e.1.1)

def cochain0Equiv : C.C0 (V := V) ≃ₗ[ℚ] (I → Fin n → ℚ) :=
  LinearEquiv.piCongrRight D.vertex

/-- The datum map is `rho_left^{-1}` on each overlap, followed only by
the identification of the vertex state with `ℚ^n`. -/
def cochain1Equiv : C.C1 (V := V) ≃ₗ[ℚ] (C.PairIndex → Fin n → ℚ) :=
  LinearEquiv.piCongrRight (fun e => (D.left e).symm.trans (D.vertex e.1.1))

theorem delta_commutes (x : C.C0 (V := V)) :
    D.cochain1Equiv (C.delta0 S x) = D.localSystem.delta (D.cochain0Equiv x) := by
  funext e
  change D.vertex e.1.1 ((D.left e).symm
      (S.res (C.overlap_left e) (x e.1.1) - S.res (C.overlap_right e) (x e.1.2))) = _
  rw [← D.left_res e, ← D.right_res e]
  simp [localSystem, overlapGraph, cochain0Equiv, GraphLocalSystem.delta]

/-- The actual cover kernel is linearly equivalent to parallel sections
of the induced local system. This part does not require absence of triples. -/
def H0Equiv : C.H0 S ≃ₗ[ℚ] D.localSystem.H0 where
  toFun x := ⟨D.cochain0Equiv x.1, by
    change D.localSystem.delta (D.cochain0Equiv x.1) = 0
    rw [← D.delta_commutes, x.2, map_zero]⟩
  invFun x := ⟨D.cochain0Equiv.symm x.1, by
    change C.delta0 S (D.cochain0Equiv.symm x.1) = 0
    apply D.cochain1Equiv.injective
    rw [D.delta_commutes, LinearEquiv.apply_symm_apply, x.2, map_zero]⟩
  left_inv x := by apply Subtype.ext; exact D.cochain0Equiv.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact D.cochain0Equiv.apply_symm_apply x.1
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact map_smul _ _ _

theorem solvable_iff (c : C.C1 (V := V)) :
    C.Solvable S c ↔ D.localSystem.Solvable (D.cochain1Equiv c) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨D.cochain0Equiv x, (D.delta_commutes x).symm.trans (congrArg _ hx)⟩
  · rintro ⟨x, hx⟩
    refine ⟨D.cochain0Equiv.symm x, D.cochain1Equiv.injective ?_⟩
    rw [D.delta_commutes, LinearEquiv.apply_symm_apply]
    exact hx

theorem H1_finrank_eq (htriples : C.triples = ∅) :
    Module.finrank ℚ (C.H1 S) = Module.finrank ℚ D.localSystem.H1 := by
  have hzero : C.delta1 S = 0 := by
    apply LinearMap.ext
    intro c
    funext t
    exact False.elim (by simpa [htriples] using t.2)
  have hker : (C.delta0ToKer S).ker = (C.delta0 S).ker := by
    ext x
    change (C.delta0ToKer S x = 0) ↔ C.delta0 S x = 0
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  have h0 := LinearMap.finrank_range_add_finrank_ker (C.delta0ToKer S)
  have h1 := Submodule.finrank_quotient_add_finrank (C.delta0ToKer S).range
  have hk : Module.finrank ℚ (C.delta1 S).ker = Module.finrank ℚ (C.C1 (V := V)) := by
    rw [hzero, LinearMap.ker_zero, finrank_top]
  rw [hker] at h0
  rw [hk] at h1
  have hg := graph_euler_identity (overlapGraph C) n D.localSystem
  have hv := D.cochain0Equiv.finrank_eq
  have he := D.cochain1Equiv.finrank_eq
  have hh := D.H0Equiv.finrank_eq
  have hv' : Module.finrank ℚ (I → Fin n → ℚ) = n * Fintype.card I := by
    rw [Module.finrank_pi_fintype]; simp [Nat.mul_comm]
  have he' : Module.finrank ℚ (C.PairIndex → Fin n → ℚ) =
      n * Fintype.card C.PairIndex := by
    rw [Module.finrank_pi_fintype]; simp [Nat.mul_comm]
  change Module.finrank ℚ (C.H1 S) + _ = _ at h1
  change _ + Module.finrank ℚ (C.H0 S) = _ at h0
  omega

end CoverRestrictionIsos
end CoverLocalSystem
end AccessRank.General

namespace AccessRank.ThresholdBridge
open Classical
attribute [local instance] Classical.propDecidable

/-- All unordered pairs of distinct vertices, with their unique increasing
representative. Signs are fixed on this scale-independent type. -/
abbrev UnorderedPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

structure SignedPairs (n : ℕ) where
  sign : UnorderedPair n → ℚ
  sign_pm : ∀ e, sign e = 1 ∨ sign e = -1

namespace SignedPairs
variable {n : ℕ} (D : SignedPairs n) (d : SurrogatePackaging.Dissimilarity (Fin n))

def atScale (t : SurrogatePackaging.Scale) (o : LooplessThresholdEdge d t → Bool) :
    SignedProbeGraph (looplessThresholdGraph d t o) :=
  looplessThresholdSigned d t o (fun e => D.sign ⟨e.1, e.2.1⟩)
    (fun e => D.sign_pm ⟨e.1, e.2.1⟩)

def canonical (t : SurrogatePackaging.Scale) := D.atScale d t (fun _ => true)

private theorem swap_equation (s a b : ℚ) (hs : s = 1 ∨ s = -1) :
    a = s * b ↔ b = s * a := by
  rcases hs with rfl | rfl <;> constructor <;> intro h <;> linarith

/-- The kernel equations depend only on the fixed signs and admitted
unordered pairs, including when orientations are chosen separately at
each scale. -/
theorem mem_kernel_iff (t : SurrogatePackaging.Scale)
    (o : LooplessThresholdEdge d t → Bool) (x : Fin n → ℚ) :
    x ∈ (D.atScale d t o).accessPresentation.readout.ker ↔
      ∀ e : UnorderedPair n, d.dist e.1.1 e.1.2 ≤ t.val →
        x e.1.2 = D.sign e * x e.1.1 := by
  rw [(D.atScale d t o).mem_readout_ker_iff]
  constructor
  · intro hx e he
    let f : LooplessThresholdEdge d t := ⟨e.1, e.2, he⟩
    have h := hx f
    change x (if o f then e.1.2 else e.1.1) =
      D.sign e * x (if o f then e.1.1 else e.1.2) at h
    cases ho : o f
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
      exact (swap_equation _ _ _ (D.sign_pm e)).mp h
    · simpa only [ho, ↓reduceIte] using h
  · intro hx e
    have h := hx ⟨e.1, e.2.1⟩ e.2.2
    change x (if o e then e.1.2 else e.1.1) =
      D.sign ⟨e.1, e.2.1⟩ * x (if o e then e.1.1 else e.1.2)
    cases ho : o e
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      exact (swap_equation _ _ _ (D.sign_pm ⟨e.1, e.2.1⟩)).mp h
    · simpa only [ho, ↓reduceIte] using h

theorem kernel_le_of_edges {t t' : SurrogatePackaging.Scale}
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool)
    (h : ∀ e : UnorderedPair n, d.dist e.1.1 e.1.2 ≤ t.val →
      d.dist e.1.1 e.1.2 ≤ t'.val) :
    (D.atScale d t' o').accessPresentation.readout.ker ≤
      (D.atScale d t o).accessPresentation.readout.ker := by
  intro x hx
  rw [D.mem_kernel_iff] at hx ⊢
  intro e he
  exact hx e (h e he)

/-- The parallel sections are nested subspaces of the same vertex space
`ℚ^n`. The existing `H0EquivReadoutKernel` identifies these with actual
rank-one local-system cohomology. -/
theorem parallelSections_antitone {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    (D.atScale d t' o').accessPresentation.readout.ker ≤
      (D.atScale d t o).accessPresentation.readout.ker :=
  D.kernel_le_of_edges d o o' (fun _ he => le_trans he h)

theorem accessSpace_monotone {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    (D.atScale d t o).accessPresentation.accessSpace ≤
      (D.atScale d t' o').accessPresentation.accessSpace := by
  intro f hf
  apply (General.mem_accessSpace_iff_ker_le _ f).mpr
  exact (D.parallelSections_antitone d h o o').trans
    ((General.mem_accessSpace_iff_ker_le _ f).mp hf)

theorem accessRank_monotone {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    (D.atScale d t o).accessPresentation.accessRank ≤
      (D.atScale d t' o').accessPresentation.accessRank :=
  Submodule.finrank_mono (D.accessSpace_monotone d h o o')

theorem balancedComponentCount_antitone {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    (D.atScale d t' o').balancedComponentCount ≤ (D.atScale d t o).balancedComponentCount := by
  have hk := Submodule.finrank_mono (D.parallelSections_antitone d h o o')
  rw [← (D.atScale d t' o').H0EquivReadoutKernel.finrank_eq,
    ← (D.atScale d t o).H0EquivReadoutKernel.finrank_eq,
    (D.atScale d t' o').rankOne_H0_finrank,
    (D.atScale d t o).rankOne_H0_finrank] at hk
  exact hk

/-- Actual local-system `H0` has the same subspace inclusion, expressed
through evaluation at the single fiber coordinate. -/
def H0Inclusion {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    (D.atScale d t' o').toLocalSystem.H0 →ₗ[ℚ] (D.atScale d t o).toLocalSystem.H0 :=
  (D.atScale d t o).H0EquivReadoutKernel.symm.toLinearMap.comp
    ((Submodule.inclusion (D.parallelSections_antitone d h o o')).comp
      (D.atScale d t' o').H0EquivReadoutKernel.toLinearMap)

theorem H0Inclusion_injective {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    Function.Injective (D.H0Inclusion d h o o') :=
  (D.atScale d t o).H0EquivReadoutKernel.symm.injective.comp
    ((Submodule.inclusion_injective (D.parallelSections_antitone d h o o')).comp
      (D.atScale d t' o').H0EquivReadoutKernel.injective)

theorem H0Inclusion_value {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool)
    (x : (D.atScale d t' o').toLocalSystem.H0) (b : Fin n) :
    (D.H0Inclusion d h o o' x).1 b 0 = x.1 b 0 := rfl

end SignedPairs

/-- A larger kernel inherits balance from the smaller kernel: the sign
potential of each balanced component takes value one at its base, and
therefore detects every closed walk in the weaker set of constraints. -/
theorem all_balanced_of_kernel_le {Vert Edge Edge' : Type*}
    [Fintype Vert] [Fintype Edge] [Fintype Edge']
    {G : OrientedGraph Vert Edge} {G' : OrientedGraph Vert Edge'}
    (S : SignedProbeGraph G) (S' : SignedProbeGraph G')
    (hker : S'.accessPresentation.readout.ker ≤ S.accessPresentation.readout.ker)
    (hbal : ∀ b, S'.BalancedAt b) : ∀ b, S.BalancedAt b := by
  intro b w
  have hx := (S.mem_readout_ker_iff _).mp (hker (S'.potential_mem_ker b (hbal b)))
  have hw := S.signed_parallel_walk (S'.potential b) hx w
  rw [S'.potential_self b (hbal b)] at hw
  simpa only [mul_one] using hw.symm

namespace SignedPairs
variable {n : ℕ} (D : SignedPairs n) (d : SurrogatePackaging.Dissimilarity (Fin n))

theorem balance_antitone {t t' : SurrogatePackaging.Scale} (h : t ≤ t')
    (o : LooplessThresholdEdge d t → Bool) (o' : LooplessThresholdEdge d t' → Bool) :
    (∀ b, (D.atScale d t' o').BalancedAt b) → ∀ b, (D.atScale d t o).BalancedAt b :=
  all_balanced_of_kernel_le _ _ (D.parallelSections_antitone d h o o')

theorem balance_orientation_iff (t : SurrogatePackaging.Scale)
    (o o' : LooplessThresholdEdge d t → Bool) :
    (∀ b, (D.atScale d t o).BalancedAt b) ↔ ∀ b, (D.atScale d t o').BalancedAt b :=
  ⟨D.balance_antitone d le_rfl o' o, D.balance_antitone d le_rfl o o'⟩

def distanceScale (e : UnorderedPair n) : SurrogatePackaging.Scale :=
  ⟨d.dist e.1.1 e.1.2, d.nonnegative _ _⟩

/-- The finite set of edge activation scales. Distinct points may have
zero dissimilarity; this definition makes no separation assumption. -/
def edgeScales : Finset SurrogatePackaging.Scale :=
  Finset.univ.image (distanceScale d)

def badScales : Finset SurrogatePackaging.Scale :=
  (edgeScales d).filter (fun t => ¬ ∀ b, (D.canonical d t).BalancedAt b)

/-- The least unbalanced activation value, or infinity when none exists.
Finite threshold scales embed by their rational value in `WithTop ℚ`. -/
def criticalScale : WithTop ℚ :=
  if h : (D.badScales d).Nonempty then ((D.badScales d).min' h).val else ⊤

/-- An unbalanced threshold already occurs at an edge activation scale
no larger than it. The largest admitted activation value yields exactly
the same constraints, so this does not assume a bounded walk length. -/
theorem unbalanced_has_activation (t : SurrogatePackaging.Scale)
    (ht : ¬ ∀ b, (D.canonical d t).BalancedAt b) :
    ∃ c ∈ D.badScales d, c ≤ t := by
  let active := (edgeScales d).filter (fun c => c ≤ t)
  have ha : active.Nonempty := by
    by_contra hnone
    apply ht
    have hpos : ∀ e : LooplessThresholdEdge d t, (D.canonical d t).sign e = 1 := by
      intro e
      exfalso
      apply hnone
      refine ⟨distanceScale d ⟨e.1, e.2.1⟩, Finset.mem_filter.mpr ⟨?_, e.2.2⟩⟩
      exact Finset.mem_image.mpr ⟨⟨e.1, e.2.1⟩, Finset.mem_univ _, rfl⟩
    intro b w
    exact (D.canonical d t).walkSign_eq_one_of_all_positive hpos w
  let c := active.max' ha
  have hc := Finset.max'_mem active ha
  have hct : c ≤ t := (Finset.mem_filter.mp hc).2
  have hbad : ¬ ∀ b, (D.canonical d c).BalancedAt b := by
    intro hbal
    apply ht
    apply all_balanced_of_kernel_le (D.canonical d t) (D.canonical d c) ?_ hbal
    apply D.kernel_le_of_edges d
    intro e he
    exact Finset.le_max' active _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, he⟩)
  exact ⟨c, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hbad⟩, hct⟩

theorem criticalScale_values : D.criticalScale d = ⊤ ∨
    ∃ c ∈ edgeScales d, D.criticalScale d = (c.val : WithTop ℚ) := by
  unfold criticalScale
  split_ifs with h
  · exact Or.inr ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ h)).1, rfl⟩
  · exact Or.inl rfl

theorem criticalScale_distance_value : D.criticalScale d = ⊤ ∨
    ∃ x y : Fin n, x ≠ y ∧ D.criticalScale d = (d.dist x y : WithTop ℚ) := by
  rcases D.criticalScale_values d with h | ⟨c, hc, heq⟩
  · exact Or.inl h
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    exact Or.inr ⟨e.1.1, e.1.2, ne_of_lt e.2, heq⟩

/-- Balance is exactly the initial segment strictly below the critical
scale, for every independently chosen orientation. In particular, the
activation value itself is excluded when the critical scale is finite. -/
theorem balanced_iff_lt_critical (t : SurrogatePackaging.Scale)
    (o : LooplessThresholdEdge d t → Bool) :
    (∀ b, (D.atScale d t o).BalancedAt b) ↔ (t.val : WithTop ℚ) < D.criticalScale d := by
  have ho := D.balance_orientation_iff d t o (fun _ => true)
  change (∀ b, (D.atScale d t o).BalancedAt b) ↔
    (∀ b, (D.canonical d t).BalancedAt b) at ho
  rw [ho]
  by_cases h : (D.badScales d).Nonempty
  · rw [criticalScale, dif_pos h, WithTop.coe_lt_coe]
    change (∀ b, (D.canonical d t).BalancedAt b) ↔ t < (D.badScales d).min' h
    have hmin := (Finset.mem_filter.mp (Finset.min'_mem (D.badScales d) h)).2
    constructor
    · intro ht
      apply lt_of_not_ge
      intro hle
      exact hmin (D.balance_antitone d hle (fun _ => true) (fun _ => true) ht)
    · intro hlt
      by_contra ht
      obtain ⟨c, hc, hct⟩ := D.unbalanced_has_activation d t ht
      have hmc := Finset.min'_le (D.badScales d) c hc
      exact (not_lt_of_ge (hmc.trans hct)) hlt
  · rw [criticalScale, dif_neg h]
    simp only [WithTop.coe_lt_top, iff_true]
    by_contra ht
    obtain ⟨c, hc, _⟩ := D.unbalanced_has_activation d t ht
    exact h ⟨c, hc⟩

/-- The finite critical value is the least dissimilarity scale having an
unbalanced closed walk. This is a minimum over actual closed walks, not
a surrogate condition on a sampled set of cycles. -/
theorem criticalScale_least_unbalanced (hfinite : D.criticalScale d ≠ ⊤) :
    ∃ c ∈ edgeScales d, D.criticalScale d = (c.val : WithTop ℚ) ∧
      (∃ b, ∃ w : (looplessThresholdGraph d c (fun _ => true)).Walk b b,
        (D.canonical d c).walkSign w ≠ 1) ∧
      ∀ t : SurrogatePackaging.Scale,
        (∃ b, ∃ w : (looplessThresholdGraph d t (fun _ => true)).Walk b b,
          (D.canonical d t).walkSign w ≠ 1) → c ≤ t := by
  have h : (D.badScales d).Nonempty := by
    by_contra hn
    exact hfinite (by simp [criticalScale, hn])
  let c := (D.badScales d).min' h
  have hc := Finset.mem_filter.mp (Finset.min'_mem (D.badScales d) h)
  have hw : ∃ b, ∃ w : (looplessThresholdGraph d c (fun _ => true)).Walk b b,
      (D.canonical d c).walkSign w ≠ 1 := by
    have hb := hc.2
    change ¬ ∀ b, ∀ w : (looplessThresholdGraph d c (fun _ => true)).Walk b b,
      (D.canonical d c).walkSign w = 1 at hb
    push_neg at hb
    exact hb
  refine ⟨c, hc.1, by simp [criticalScale, h, c], hw, ?_⟩
  intro t ht
  have hb : ¬ ∀ b, (D.canonical d t).BalancedAt b := by
    rintro hbal
    obtain ⟨b, w, hw⟩ := ht
    exact hw (hbal b w)
  obtain ⟨a, ha, hat⟩ := D.unbalanced_has_activation d t hb
  exact (Finset.min'_le (D.badScales d) a ha).trans hat

theorem criticalScale_top_iff : D.criticalScale d = ⊤ ↔
    ∀ t : SurrogatePackaging.Scale, ∀ b, (D.canonical d t).BalancedAt b := by
  constructor
  · intro h t
    apply (D.balanced_iff_lt_critical d t (fun _ => true)).mpr
    simp [h]
  · intro h
    by_contra hn
    obtain ⟨c, _, _, hw, _⟩ := D.criticalScale_least_unbalanced d hn
    obtain ⟨b, w, hw⟩ := hw
    exact hw (h c b w)

/-- A convenient exact-value criterion: an unbalanced closed walk at `c`
and balance at every earlier scale determine the critical value. -/
theorem criticalScale_eq_of_first (c : SurrogatePackaging.Scale)
    (hc : ¬ ∀ b, (D.canonical d c).BalancedAt b)
    (hbefore : ∀ t : SurrogatePackaging.Scale, t < c →
      ∀ b, (D.canonical d t).BalancedAt b) :
    D.criticalScale d = (c.val : WithTop ℚ) := by
  have hn : D.criticalScale d ≠ ⊤ := by
    intro htop
    exact hc ((D.criticalScale_top_iff d).mp htop c)
  obtain ⟨a, _, ha, hw, hleast⟩ := D.criticalScale_least_unbalanced d hn
  have hac : a ≤ c := by
    apply hleast c
    change ¬ ∀ b, ∀ w : (looplessThresholdGraph d c (fun _ => true)).Walk b b,
      (D.canonical d c).walkSign w = 1 at hc
    push_neg at hc
    exact hc
  have hca : c ≤ a := by
    by_contra hlt
    have hb := hbefore a (lt_of_not_ge hlt)
    obtain ⟨b, w, hw⟩ := hw
    exact hw (hb b w)
  have heq := le_antisymm hac hca
  simpa [heq] using ha

/-- The signed tolerance bridge, now with its exact critical-scale scope
and the original P10 component functor on the right-hand rank formula. -/
theorem accessRank_eq_P10_iff_lt_critical (t : SurrogatePackaging.Scale)
    (o : LooplessThresholdEdge d t → Bool) :
    (D.atScale d t o).accessPresentation.accessRank = n -
      Fintype.card (SurrogatePackaging.componentFunctor.obj
        ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) ↔
      (t.val : WithTop ℚ) < D.criticalScale d :=
  (loopless_access_rank_eq_P10_iff_balanced d t o (D.atScale d t o)).trans
    (D.balanced_iff_lt_critical d t o)

end SignedPairs
end AccessRank.ThresholdBridge
