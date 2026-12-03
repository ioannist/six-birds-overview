import LadderCompose.BlockBalance

namespace LadderCompose

universe u v

namespace FiniteFiberTransport

variable {Z : Type u} {X : Type v}
variable [Fintype Z] [Fintype X] [DecidableEq Z] [DecidableEq X]

private def pos (e : Row Z) (z : Z) : Rat := max (e z) 0
private def neg (e : Row Z) (z : Z) : Rat := max (-e z) 0

private def mass (f : ReachedLens Z X) (e : Row Z) (x : X) : Rat :=
  ∑ z, if x = f.map z then pos e z else 0

private def weight (f : ReachedLens Z X) (e : Row Z) (z z' : Z) : Rat :=
  if f.map z = f.map z' then pos e z * neg e z' / mass f e (f.map z) else 0

theorem pos_nonneg (e : Row Z) (z : Z) : 0 ≤ pos e z :=
  le_max_right _ _

theorem neg_nonneg (e : Row Z) (z : Z) : 0 ≤ neg e z :=
  le_max_right _ _

theorem mass_nonneg (f : ReachedLens Z X) (e : Row Z) (x : X) :
    0 ≤ mass f e x := by
  unfold mass
  exact Finset.sum_nonneg (fun z _ => by split_ifs <;> [exact pos_nonneg e z; exact le_refl 0])

theorem weight_nonneg (f : ReachedLens Z X) (e : Row Z) (z z' : Z) :
    0 ≤ weight f e z z' := by
  unfold weight
  split_ifs
  · exact div_nonneg (mul_nonneg (pos_nonneg e z) (neg_nonneg e z'))
      (mass_nonneg f e (f.map z))
  · rfl

theorem pos_eq_zero_of_mass_zero
    (f : ReachedLens Z X) (e : Row Z) (z : Z)
    (hm : mass f e (f.map z) = 0) : pos e z = 0 := by
  have hnonneg : ∀ w ∈ (Finset.univ : Finset Z),
      0 ≤ (if f.map z = f.map w then pos e w else 0) := by
    intro w _
    split_ifs <;> [exact pos_nonneg e w; exact le_refl 0]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hm z (Finset.mem_univ z)
  simpa [pos] using hz

theorem neg_eq_zero_of_mass_zero
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e)
    (z : Z) (hm : mass f e (f.map z) = 0) : neg e z = 0 := by
  have hneg : (∑ w, if f.map z = f.map w then neg e w else 0) = 0 := by
    simpa [mass, pos, neg] using
      ((blockBalanced_fiber_positive_eq_negative f e he (f.map z)).symm.trans hm)
  have hnonneg : ∀ w ∈ (Finset.univ : Finset Z),
      0 ≤ (if f.map z = f.map w then neg e w else 0) := by
    intro w _
    split_ifs <;> [exact neg_nonneg e w; exact le_refl 0]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg z (Finset.mem_univ z)
  simpa [neg] using hz

/-- The positive marginal of the within-fiber product coupling. -/
theorem left_marginal
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e) (z : Z) :
    (∑ z', weight f e z z') = pos e z := by
  classical
  let m := mass f e (f.map z)
  have hmneg : (∑ z', if f.map z = f.map z' then neg e z' else 0) = m := by
    simpa [m, mass, pos, neg] using
      (blockBalanced_fiber_positive_eq_negative f e he (f.map z)).symm
  calc
    (∑ z', weight f e z z') =
        ∑ z', pos e z * (if f.map z = f.map z' then neg e z' else 0) / m := by
          apply Finset.sum_congr rfl
          intro z' _
          by_cases h : f.map z = f.map z' <;> simp [weight, m, h]
    _ = pos e z * (∑ z', if f.map z = f.map z' then neg e z' else 0) / m := by
          rw [Finset.mul_sum, ← Finset.sum_div]
    _ = pos e z := by
          rw [hmneg]
          by_cases hm : m = 0
          · simp [hm, pos_eq_zero_of_mass_zero f e z hm]
          · field_simp

/-- The negative marginal of the within-fiber product coupling. -/
theorem right_marginal
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e) (z' : Z) :
    (∑ z, weight f e z z') = neg e z' := by
  classical
  let m := mass f e (f.map z')
  calc
    (∑ z, weight f e z z') =
        ∑ z, (if f.map z' = f.map z then pos e z else 0) * neg e z' / m := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases h : f.map z' = f.map z
          · simp only [weight, if_pos h.symm, if_pos h]
            rw [← h]
          · have h' : f.map z ≠ f.map z' := Ne.symm h
            simp [weight, h, h', m]
    _ = (∑ z, if f.map z' = f.map z then pos e z else 0) * neg e z' / m := by
          rw [Finset.sum_mul, ← Finset.sum_div]
    _ = neg e z' := by
          change m * neg e z' / m = neg e z'
          by_cases hm : m = 0
          · simp [hm, neg_eq_zero_of_mass_zero f e he z' hm]
          · field_simp

theorem total_weight
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e) :
    (∑ p : Z × Z, weight f e p.1 p.2) = tv e := by
  rw [Fintype.sum_prod_type]
  simp_rw [left_marginal f e he]
  exact (tv_eq_positiveMass_of_rowMass_zero e
    (blockBalanced_rowMass_zero f e he)).symm

theorem pos_sub_neg (e : Row Z) (z : Z) :
    pos e z - neg e z = e z := by
  unfold pos neg
  by_cases hz : 0 ≤ e z
  · rw [max_eq_left hz, max_eq_right (show -e z ≤ 0 by linarith)]
    ring
  · have hz' : e z ≤ 0 := le_of_lt (lt_of_not_ge hz)
    rw [max_eq_right hz', max_eq_left (show 0 ≤ -e z by linarith)]
    ring

theorem pair_sum_reconstruct
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e) (a : Z) :
    (∑ p : Z × Z, weight f e p.1 p.2 *
      (dirac p.1 a - dirac p.2 a)) = e a := by
  have hleft : (∑ p : Z × Z, weight f e p.1 p.2 * dirac p.1 a) =
      ∑ z', weight f e a z' := by
    rw [Fintype.sum_prod_type]
    simp [dirac, mul_ite, Finset.sum_ite_eq']
  have hright : (∑ p : Z × Z, weight f e p.1 p.2 * dirac p.2 a) =
      ∑ z, weight f e z a := by
    rw [Fintype.sum_prod_type]
    simp [dirac, mul_ite, Finset.sum_ite_eq']
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hleft, hright,
    left_marginal f e he, right_marginal f e he]
  exact pos_sub_neg e a

abbrev SamePair (f : ReachedLens Z X) :=
  {p : Z × Z // f.map p.1 = f.map p.2}

private def pairTerm (f : ReachedLens Z X) (e : Row Z)
    (p : SamePair f) : FiberDifferenceTerm f where
  weight := weight f e p.1.1 p.1.2
  weight_nonnegative := weight_nonneg f e p.1.1 p.1.2
  left := p.1.1
  right := p.1.2
  sameFiber := p.2

private noncomputable def terms (f : ReachedLens Z X) (e : Row Z) :
    List (FiberDifferenceTerm f) :=
  (Finset.univ : Finset (SamePair f)).toList.map (pairTerm f e)

theorem sum_samePairs_eq_sum_all
    (f : ReachedLens Z X) (g : Z × Z → Rat)
    (hg : ∀ p, f.map p.1 ≠ f.map p.2 → g p = 0) :
    (∑ p : SamePair f, g p.1) = ∑ p : Z × Z, g p := by
  classical
  let s : Finset (Z × Z) := Finset.univ.filter
    (fun p => f.map p.1 = f.map p.2)
  have hs : ∀ p : Z × Z, p ∈ s ↔ f.map p.1 = f.map p.2 := by
    intro p
    simp [s]
  have hsub : (∑ p ∈ s, g p) = ∑ p : SamePair f, g p.1 :=
    Finset.sum_subtype (F := inferInstanceAs (Fintype (SamePair f))) s hs g
  rw [← hsub, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : f.map p.1 = f.map p.2
  · simp [hp]
  · simp [hp, hg p hp]

theorem sumFiberTerms_apply
    (f : ReachedLens Z X) (ts : List (FiberDifferenceTerm f)) (a : Z) :
    sumFiberTerms ts a = (ts.map (fun t => t.row a)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sumFiberTerms, addRow, ih]

theorem fiberWeightSum_eq_list_sum
    (f : ReachedLens Z X) (ts : List (FiberDifferenceTerm f)) :
    fiberWeightSum ts = (ts.map (fun t => t.weight)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [fiberWeightSum, ih]

theorem terms_reconstruct
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e) :
    sumFiberTerms (terms f e) = e := by
  classical
  funext a
  rw [sumFiberTerms_apply]
  simp only [terms, List.map_map, Function.comp_def, Finset.sum_map_toList]
  change (∑ p : SamePair f, weight f e p.1.1 p.1.2 *
    (dirac p.1.1 a - dirac p.1.2 a)) = e a
  rw [sum_samePairs_eq_sum_all f
    (fun p => weight f e p.1 p.2 * (dirac p.1 a - dirac p.2 a))]
  · exact pair_sum_reconstruct f e he a
  · intro p hp
    simp [weight, hp]

theorem terms_weight_exact
    (f : ReachedLens Z X) (e : Row Z) (he : BlockBalanced f e) :
    fiberWeightSum (terms f e) = tv e := by
  classical
  rw [fiberWeightSum_eq_list_sum]
  simp only [terms, List.map_map, Function.comp_def, Finset.sum_map_toList]
  change (∑ p : SamePair f, weight f e p.1.1 p.1.2) = tv e
  rw [sum_samePairs_eq_sum_all f (fun p => weight f e p.1 p.2)]
  · exact total_weight f e he
  · intro p hp
    simp [weight, hp]

/-- Explicit finite product coupling, expressed in the list representation
required by the existing transport API. -/
noncomputable def decomposition (f : ReachedLens Z X) (e : Row Z)
    (he : BlockBalanced f e) : FiberTransportDecomposition f e where
  terms := terms f e
  reconstruct := terms_reconstruct f e he
  weight_exact := terms_weight_exact f e he

/-- Finite within-fiber transport is complete for every reached lens. -/
theorem transportComplete (f : ReachedLens Z X) : TransportComplete f := by
  intro e he
  exact ⟨decomposition f e he⟩

end FiniteFiberTransport

end LadderCompose
