import AccessRank.General.J7
import AccessRank.General.Induced
import AccessRank.General.Quotient

namespace AccessRank.General

universe u v

section LocalRestrictions
variable {P : Type u} [PartialOrder P] {V : P → Type v}
    [∀ U, AddCommGroup (V U)] [∀ U, Module ℚ (V U)]
    [∀ U, FiniteDimensional ℚ (V U)]

/-- Compatibility with the identity inclusion is automatic for arbitrary
contextwise presentations; no global access presheaf is assumed. -/
theorem local_compatible_id (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U)) (U : P) :
    (A U).readout.ker ≤ ((A U).readout.comp (S.res (W := U) (U := U) le_rfl)).ker := by
  rw [S.res_id]
  simp

/-- Two locally compatible inclusions have a compatible composite. -/
theorem local_compatible_trans (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U))
    {X W U : P} (hXW : X ≤ W) (hWU : W ≤ U)
    (hWUcomp : (A U).readout.ker ≤ ((A W).readout.comp (S.res hWU)).ker)
    (hXWcomp : (A W).readout.ker ≤ ((A X).readout.comp (S.res hXW)).ker) :
    (A U).readout.ker ≤ ((A X).readout.comp (S.res (hXW.trans hWU))).ker := by
  intro x hx
  have hz := hXWcomp (hWUcomp hx)
  change (A X).readout (S.res hXW (S.res hWU x)) = 0 at hz
  change (A X).readout (S.res (hXW.trans hWU) x) = 0
  rwa [S.res_twice hXW hWU x] at hz

/-- A quotient restriction constructed from compatibility of this single
inclusion. This is the `mapQ` construction used by `compatible_iff_induced`. -/
def localQuotientRes (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U))
    {W U : P} (h : W ≤ U)
    (hc : (A U).readout.ker ≤ ((A W).readout.comp (S.res h)).ker) :
    (A U).accessQuotient →ₗ[ℚ] (A W).accessQuotient :=
  (A U).readout.ker.mapQ (A W).readout.ker (S.res h) (fun _ hx => hc hx)

theorem localQuotientRes_projection (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U))
    {W U : P} (h : W ≤ U)
    (hc : (A U).readout.ker ≤ ((A W).readout.comp (S.res h)).ker) :
    (localQuotientRes S A h hc).comp (accessProjection A U) =
      (accessProjection A W).comp (S.res h) := by
  ext x
  rfl

/-- The locally induced map is the unique map agreeing on state classes. -/
theorem localQuotientRes_unique (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U))
    {W U : P} (h : W ≤ U)
    (hc : (A U).readout.ker ≤ ((A W).readout.comp (S.res h)).ker)
    (q : (A U).accessQuotient →ₗ[ℚ] (A W).accessQuotient)
    (hq : q.comp (accessProjection A U) = (accessProjection A W).comp (S.res h)) :
    q = localQuotientRes S A h hc := by
  apply induced_unique A
  exact hq.trans (localQuotientRes_projection S A h hc).symm

theorem localQuotientRes_id (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U)) (U : P) :
    localQuotientRes S A (W := U) (U := U) le_rfl (local_compatible_id S A U) =
      LinearMap.id := by
  apply induced_unique A
  ext x
  simp [localQuotientRes, accessProjection, S.res_id]

/-- Local quotient maps compose under just the two displayed kernel
compatibilities. Compatibility of the direct inclusion is derived. -/
theorem localQuotientRes_comp (S : StatePresheaf V) (A : ∀ U, LinearAccess (V U))
    {X W U : P} (hXW : X ≤ W) (hWU : W ≤ U)
    (hWUcomp : (A U).readout.ker ≤ ((A W).readout.comp (S.res hWU)).ker)
    (hXWcomp : (A W).readout.ker ≤ ((A X).readout.comp (S.res hXW)).ker) :
    (localQuotientRes S A hXW hXWcomp).comp (localQuotientRes S A hWU hWUcomp) =
      localQuotientRes S A (hXW.trans hWU)
        (local_compatible_trans S A hXW hWU hWUcomp hXWcomp) := by
  apply induced_unique A
  ext x
  simp [localQuotientRes, accessProjection, Submodule.mapQ_apply,
    S.res_twice hXW hWU x]
end LocalRestrictions

end AccessRank.General

namespace AccessRank.ThresholdBridge

open Classical
attribute [local instance] Classical.propDecidable

variable {n : ℕ} (d : SurrogatePackaging.Dissimilarity (Fin n))
    (t : SurrogatePackaging.Scale)

/-- The tolerance bridge depends on walk reachability, not on keeping
ordered duplicate edges or diagonal edges in the chosen graph. -/
theorem access_rank_eq_P10_of_same_reach {Edge : Type*} [Fintype Edge]
    (G : OrientedGraph (Fin n) Edge)
    (hreach : ∀ a b, Nonempty (G.Walk a b) ↔ Nonempty ((thresholdGraph d t).Walk a b))
    (S : SignedProbeGraph G) :
    S.accessPresentation.accessRank = n -
      Fintype.card (SurrogatePackaging.componentFunctor.obj
        ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) ↔
      ∀ b, S.BalancedAt b := by
  have hcomp : S.component = (thresholdSigned d t).component := by
    funext a
    ext b
    exact hreach a b
  have hcount : S.componentCount =
      Fintype.card (SurrogatePackaging.componentFunctor.obj
        ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) := by
    rw [← componentCount_eq_P10 d t]
    unfold SignedProbeGraph.componentCount
    rw [hcomp]
  rw [← hcount]
  simpa only [Fintype.card_fin] using S.access_rank_eq_component_count_iff_balanced

/-- One representative `i < j` for each unordered pair of distinct
threshold-neighbouring points. The order selects a representative only;
it does not fix the orientation. -/
abbrev LooplessThresholdEdge :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ d.dist p.1 p.2 ≤ t.val}

/-- The paper's loopless threshold graph, with an arbitrary independent
orientation choice on every unordered edge. -/
def looplessThresholdGraph (orientation : LooplessThresholdEdge d t → Bool) :
    OrientedGraph (Fin n) (LooplessThresholdEdge d t) where
  source e := if orientation e then e.1.1 else e.1.2
  target e := if orientation e then e.1.2 else e.1.1

theorem looplessThresholdGraph_no_loops (orientation : LooplessThresholdEdge d t → Bool)
    (e : LooplessThresholdEdge d t) :
    (looplessThresholdGraph d t orientation).source e ≠
      (looplessThresholdGraph d t orientation).target e := by
  cases h : orientation e <;> simp [looplessThresholdGraph, h, ne_of_lt e.2.1,
    (ne_of_lt e.2.1).symm]

/-- Transport reachability when every chosen edge can be walked in the
other graph. Traversing an edge backwards uses the reversed witness. -/
theorem walkReach_of_edgeWalks {Vert Edge Edge' : Type*} [Fintype Vert]
    [Fintype Edge] [Fintype Edge'] (G : OrientedGraph Vert Edge)
    (H : OrientedGraph Vert Edge')
    (hedge : ∀ e, Nonempty (H.Walk (G.source e) (G.target e))) {a b : Vert} :
    Nonempty (G.Walk a b) → Nonempty (H.Walk a b) := by
  rintro ⟨w⟩
  induction w with
  | nil => exact ⟨.nil _⟩
  | snoc w e forward joined ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨q⟩ := hedge e
    cases forward with
    | true =>
      change G.source e = _ at joined
      rw [← joined] at p
      exact ⟨p.append q⟩
    | false =>
      change G.target e = _ at joined
      rw [← joined] at p
      exact ⟨p.append q.reverse⟩

theorem looplessThreshold_edge_walk (orientation : LooplessThresholdEdge d t → Bool)
    (e : LooplessThresholdEdge d t) :
    Nonempty ((looplessThresholdGraph d t orientation).Walk e.1.1 e.1.2) := by
  cases h : orientation e
  · have w := OrientedGraph.Walk.snoc
      (OrientedGraph.Walk.nil e.1.1 : (looplessThresholdGraph d t orientation).Walk _ _)
      e false (by simp [OrientedGraph.stepSource, looplessThresholdGraph, h])
    have ht : (looplessThresholdGraph d t orientation).stepTarget e false = e.1.2 := by
      simp [OrientedGraph.stepTarget, looplessThresholdGraph, h]
    rw [ht] at w
    exact ⟨w⟩
  · have w := OrientedGraph.Walk.snoc
      (OrientedGraph.Walk.nil e.1.1 : (looplessThresholdGraph d t orientation).Walk _ _)
      e true (by simp [OrientedGraph.stepSource, looplessThresholdGraph, h])
    have ht : (looplessThresholdGraph d t orientation).stepTarget e true = e.1.2 := by
      simp [OrientedGraph.stepTarget, looplessThresholdGraph, h]
    rw [ht] at w
    exact ⟨w⟩

/-- Removing loops and retaining one orientation per unordered edge
preserves the exact threshold walk-reachability relation. -/
theorem looplessThreshold_same_reach (orientation : LooplessThresholdEdge d t → Bool)
    (a b : Fin n) :
    Nonempty ((looplessThresholdGraph d t orientation).Walk a b) ↔
      Nonempty ((thresholdGraph d t).Walk a b) := by
  constructor
  · apply walkReach_of_edgeWalks
    intro e
    have hdist : d.dist (looplessThresholdGraph d t orientation |>.source e)
        (looplessThresholdGraph d t orientation |>.target e) ≤ t.val := by
      cases h : orientation e
      · simpa [looplessThresholdGraph, h, d.symmetric] using e.2.2
      · simpa [looplessThresholdGraph, h] using e.2.2
    let f : {p : Fin n × Fin n // d.dist p.1 p.2 ≤ t.val} :=
      ⟨((looplessThresholdGraph d t orientation).source e,
        (looplessThresholdGraph d t orientation).target e), hdist⟩
    exact ⟨.snoc (.nil _) f true rfl⟩
  · apply walkReach_of_edgeWalks
    intro e
    rcases lt_trichotomy e.1.1 e.1.2 with hlt | heq | hgt
    · exact looplessThreshold_edge_walk d t orientation ⟨e.1, hlt, e.2⟩
    · simpa [thresholdGraph, heq] using
        (show Nonempty ((looplessThresholdGraph d t orientation).Walk e.1.2 e.1.2) from
          ⟨.nil _⟩)
    · let f : LooplessThresholdEdge d t :=
        ⟨(e.1.2, e.1.1), hgt, by simpa only [d.symmetric] using e.2⟩
      obtain ⟨w⟩ := looplessThreshold_edge_walk d t orientation f
      exact ⟨w.reverse⟩

/-- The signed tolerance bridge on the paper's actual loopless graph,
for every orientation choice and every signed-probe assignment. -/
theorem loopless_access_rank_eq_P10_iff_balanced
    (orientation : LooplessThresholdEdge d t → Bool)
    (S : SignedProbeGraph (looplessThresholdGraph d t orientation)) :
    S.accessPresentation.accessRank = n -
      Fintype.card (SurrogatePackaging.componentFunctor.obj
        ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) ↔
      ∀ b, S.BalancedAt b :=
  access_rank_eq_P10_of_same_reach d t _ (looplessThreshold_same_reach d t orientation) S

/-- Arbitrary signs on the unordered edges, retained when orientations
are changed. -/
def looplessThresholdSigned (orientation : LooplessThresholdEdge d t → Bool)
    (sign : LooplessThresholdEdge d t → ℚ) (hpm : ∀ e, sign e = 1 ∨ sign e = -1) :
    SignedProbeGraph (looplessThresholdGraph d t orientation) where
  sign := sign
  sign_pm := hpm

private theorem sign_equation_swap (s a b : ℚ) (hs : s * s = 1) :
    a = s * b ↔ b = s * a := by
  constructor <;> intro h <;> rw [h, ← mul_assoc, hs, one_mul]

/-- Reversing chosen orientations preserves the signed readout kernel,
and therefore access rank, for the same arbitrary signs on unordered edges. -/
theorem loopless_access_rank_orientation_independent
    (orientation orientation' : LooplessThresholdEdge d t → Bool)
    (sign : LooplessThresholdEdge d t → ℚ) (hpm : ∀ e, sign e = 1 ∨ sign e = -1) :
    (looplessThresholdSigned d t orientation sign hpm).accessPresentation.accessRank =
      (looplessThresholdSigned d t orientation' sign hpm).accessPresentation.accessRank := by
  let S := looplessThresholdSigned d t orientation sign hpm
  let S' := looplessThresholdSigned d t orientation' sign hpm
  have hker : S.accessPresentation.readout.ker = S'.accessPresentation.readout.ker := by
    ext x
    rw [S.mem_readout_ker_iff, S'.mem_readout_ker_iff]
    apply forall_congr'
    intro e
    have hsign : sign e * sign e = 1 := S.sign_sq_one e
    change (x (if orientation e then e.1.2 else e.1.1) =
        sign e * x (if orientation e then e.1.1 else e.1.2)) ↔
      (x (if orientation' e then e.1.2 else e.1.1) =
        sign e * x (if orientation' e then e.1.1 else e.1.2))
    cases orientation e <;> cases orientation' e <;> simp only [Bool.false_eq_true,
      ↓reduceIte, iff_self]
    · exact sign_equation_swap _ _ _ hsign
    · exact sign_equation_swap _ _ _ hsign
  have hS := (General.accessRank_rankNullity S.accessPresentation).2
  have hS' := (General.accessRank_rankNullity S'.accessPresentation).2
  rw [hker] at hS
  exact Nat.add_right_cancel (hS.trans hS'.symm)

end AccessRank.ThresholdBridge
