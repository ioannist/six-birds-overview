import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact optimization of the scalar Young trace budget, including zero endpoints. -/
noncomputable section
open Filter
open scoped Topology
namespace SixBirdsNeedles.MainCore

/-- Scalar trace of the weighted source/bridge budget. -/
def youngTrace (a b t : ℝ) : ℝ := (1 + t) * a + (1 + t⁻¹) * b

private theorem young_square_identity (x y t : ℝ) (ht : t ≠ 0) :
    t * (youngTrace (x ^ 2) (y ^ 2) t - (x + y) ^ 2) = (x * t - y) ^ 2 := by
  unfold youngTrace
  field_simp
  ring

/-- Sharp lower bound for every admissible splitting parameter. -/
theorem youngTrace_lower {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ youngTrace a b t := by
  have hi := young_square_identity (Real.sqrt a) (Real.sqrt b) t ht.ne'
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hi
  have hn := sq_nonneg (Real.sqrt a * t - Real.sqrt b)
  nlinarith

/-- When both contributions are positive the best split is attained at sqrt(b)/sqrt(a). -/
theorem youngTrace_optimum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.sqrt b / Real.sqrt a ∧
    youngTrace a b (Real.sqrt b / Real.sqrt a) = (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have ht := div_pos hsb hsa
  refine ⟨ht, ?_⟩
  have hi := young_square_identity (Real.sqrt a) (Real.sqrt b)
    (Real.sqrt b / Real.sqrt a) ht.ne'
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at hi
  have hz : Real.sqrt a * (Real.sqrt b / Real.sqrt a) - Real.sqrt b = 0 := by
    field_simp
    ring
  rw [hz] at hi
  nlinarith

/-- The infimum formula includes boundary cases where no positive finite minimizer exists. -/
theorem optimized_trace_infimum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sInf (Set.range (fun t : {t : ℝ // 0 < t} => youngTrace a b t)) =
      (Real.sqrt a + Real.sqrt b) ^ 2 := by
  let values := Set.range (fun t : {t : ℝ // 0 < t} => youngTrace a b t)
  have hbounded : BddBelow values := ⟨(Real.sqrt a + Real.sqrt b) ^ 2, by
    rintro x ⟨t, rfl⟩
    exact youngTrace_lower ha hb t.property⟩
  apply le_antisymm
  · let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have he : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
    have hupper (n : ℕ) : sInf values ≤ (Real.sqrt (a + e n) + Real.sqrt (b + e n)) ^ 2 := by
      have ha' : 0 < a + e n := add_pos_of_nonneg_of_pos ha (he n)
      have hb' : 0 < b + e n := add_pos_of_nonneg_of_pos hb (he n)
      obtain ⟨ht, hopt⟩ := youngTrace_optimum ha' hb'
      let t := Real.sqrt (b + e n) / Real.sqrt (a + e n)
      have hle : youngTrace a b t ≤ youngTrace (a + e n) (b + e n) t := by
        dsimp [youngTrace]
        have ht' : 0 < t := ht
        gcongr <;> linarith [he n]
      exact (csInf_le hbounded (show youngTrace a b t ∈ values from ⟨⟨t, ht⟩, rfl⟩)).trans
        (hle.trans_eq hopt)
    have he0 : Tendsto e atTop (𝓝 0) := by
      simpa [e, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ha0 : Tendsto (fun n => a + e n) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add he0
    have hb0 : Tendsto (fun n => b + e n) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add he0
    have ht := (ha0.sqrt.add hb0.sqrt).pow 2
    have ht' : Tendsto (fun n => (Real.sqrt (a + e n) + Real.sqrt (b + e n)) ^ 2)
        atTop (𝓝 ((Real.sqrt a + Real.sqrt b) ^ 2)) := by simpa using ht
    exact ge_of_tendsto ht' (Eventually.of_forall hupper)
  · apply le_csInf (show values.Nonempty from ⟨youngTrace a b 1, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩)
    rintro x ⟨t, rfl⟩
    exact youngTrace_lower ha hb t.property

/-- Vanishing source and bridge traces force the optimized scalar budget to vanish. -/
theorem optimized_trace_tendsto_zero (a b : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (a n) + Real.sqrt (b n)) ^ 2) atTop (𝓝 0) := by
  simpa using (ha.sqrt.add hb.sqrt).pow 2

end SixBirdsNeedles.MainCore
