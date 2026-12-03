import QuantitativeClosures.Completion.Unbounded.ScalarL2Restriction

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
variable {X : Type*} [MeasurableSpace X]

theorem scalarL2Product_memLp (μ : Measure X) (h : X → ℝ) (hm : Measurable h)
    (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M) (v : Lp ℝ 2 μ) : MemLp (fun x => h x * v x) 2 μ := by
  apply (Lp.memLp v).of_le_mul (c := M) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  exact Filter.Eventually.of_forall (fun x => by
    change ‖h x * v x‖ ≤ M*‖v x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

/-- Multiplication by a genuinely bounded measurable real scalar function
on the scalar L2 quotient. -/
def scalarL2MultiplierLinear (μ : Measure X) (h : X → ℝ) (hm : Measurable h)
    (M : ℝ) (hb : ∀ x, ‖h x‖ ≤ M) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun v := (scalarL2Product_memLp μ h hm M hb v).toLp (fun x => h x * v x)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(scalarL2Product_memLp μ h hm M hb (u+v)).coeFn_toLp,
      (scalarL2Product_memLp μ h hm M hb u).coeFn_toLp,
      (scalarL2Product_memLp μ h hm M hb v).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((scalarL2Product_memLp μ h hm M hb u).toLp (fun x => h x*u x))
        ((scalarL2Product_memLp μ h hm M hb v).toLp (fun x => h x*v x))] with x huv hu hv hs hout
    simp only [huv, hout, Pi.add_apply, hu, hv, hs]
    ring
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(scalarL2Product_memLp μ h hm M hb (a • v)).coeFn_toLp,
      (scalarL2Product_memLp μ h hm M hb v).coeFn_toLp, Lp.coeFn_smul a v,
      Lp.coeFn_smul a ((scalarL2Product_memLp μ h hm M hb v).toLp (fun x => h x*v x))] with x hav hv hs hout
    simp only [RingHom.id_apply, hav, hout, Pi.smul_apply, hv, hs, smul_eq_mul]
    ring

theorem scalarL2MultiplierLinear_bound (μ : Measure X) (h : X → ℝ) (hm : Measurable h)
    (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ x, ‖h x‖ ≤ M) (v : Lp ℝ 2 μ) :
    ‖scalarL2MultiplierLinear μ h hm M hb v‖ ≤ M*‖v‖ := by
  change ‖(scalarL2Product_memLp μ h hm M hb v).toLp (fun x => h x*v x)‖ ≤ M*‖v‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(scalarL2Product_memLp μ h hm M hb v).coeFn_toLp] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

def scalarL2Multiplier (μ : Measure X) (h : X → ℝ) (hm : Measurable h)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖h x‖ ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (scalarL2MultiplierLinear μ h hm M hb).mkContinuous M
    (scalarL2MultiplierLinear_bound μ h hm M hM hb)

theorem scalarL2Multiplier_toLp (μ : Measure X) (h : X → ℝ) (hm : Measurable h)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖h x‖ ≤ M)
    (v : X → ℝ) (hv : MemLp v 2 μ) (hhv : MemLp (fun x => h x * v x) 2 μ) :
    scalarL2Multiplier μ h hm M hM hb (hv.toLp v) = hhv.toLp (fun x => h x*v x) := by
  change (scalarL2Product_memLp μ h hm M hb (hv.toLp v)).toLp (fun x => h x*(hv.toLp v) x) = _
  apply Lp.ext
  filter_upwards [(scalarL2Product_memLp μ h hm M hb (hv.toLp v)).coeFn_toLp,
    hv.coeFn_toLp, hhv.coeFn_toLp] with x hprod hx hout
  rw [hprod, hx, hout]

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]

theorem scalarL2Multiplier_continuous (μ : Measure X) [IsFiniteMeasure μ]
    (h : C(X, ℝ)) (u : C(X, ℝ)) :
    scalarL2Multiplier μ h h.continuous.measurable ‖h‖ (norm_nonneg h)
      (fun x => h.norm_coe_le_norm x) (ContinuousMap.toLp 2 μ ℝ u) =
      ContinuousMap.toLp 2 μ ℝ (h*u) := by
  change (scalarL2Product_memLp μ h h.continuous.measurable ‖h‖
    (fun x => h.norm_coe_le_norm x) (ContinuousMap.toLp 2 μ ℝ u)).toLp
    (fun x => h x * ContinuousMap.toLp 2 μ ℝ u x) = _
  apply Lp.ext
  filter_upwards [(scalarL2Product_memLp μ h h.continuous.measurable ‖h‖
    (fun x => h.norm_coe_le_norm x) (ContinuousMap.toLp 2 μ ℝ u)).coeFn_toLp,
    u.coeFn_toLp (p := 2) (𝕜 := ℝ) μ, (h*u).coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with x hprod hx hout
  rw [hprod, hx, hout]
  rfl

end QuantitativeClosures.Completion.Unbounded
