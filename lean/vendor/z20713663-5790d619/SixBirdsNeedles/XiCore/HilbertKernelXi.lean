import SixBirdsNeedles.XiCore.AuditResidual

/-!
The fixed-target identity-audit XI residual has a Hilbert-space form:
orthogonal projection onto the kernel of the native probe. This definition
does not invert an infinite-dimensional covariance operator. It agrees with
the existing finite-dimensional Schur residual where that expression is
defined. The native currency is projection onto the orthogonal complement.
-/

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def hilbertKernelXi (L : E →L[ℝ] F) : E →L[ℝ] E :=
  L.ker.starProjection

def hilbertNativeCurrency (L : E →L[ℝ] F) : E →L[ℝ] E :=
  L.kerᗮ.starProjection

/-- Exact whole-state currency, with the native and residual channels
orthogonal. This is the identity-audit analogue of the original-energy
XI decomposition. -/
theorem hilbert_xi_currency (L : E →L[ℝ] F) (v : E) :
    ‖v‖ ^ 2 = ‖hilbertNativeCurrency L v‖ ^ 2 +
      ‖hilbertKernelXi L v‖ ^ 2 := by
  simpa [hilbertKernelXi, hilbertNativeCurrency, add_comm] using
    (L.ker.norm_sq_eq_add_norm_sq_starProjection v)

/-- One problem-independent strong-state absorption theorem. The native
payment must be proved by each instance; the only supplied closure is the
subunit residual fraction on the realized state. -/
theorem hilbert_xi_absorption (L : E →L[ℝ] F) (v : E)
    (K q : ℝ) (hq : q < 1)
    (hnative : ‖hilbertNativeCurrency L v‖ ^ 2 ≤ K)
    (hresidual : ‖hilbertKernelXi L v‖ ^ 2 ≤ q * ‖v‖ ^ 2) :
    ‖v‖ ^ 2 ≤ K / (1 - q) := by
  have hsplit := hilbert_xi_currency L v
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  nlinarith

/-- XI residual control transports through every bounded linear observable.
This is a realized-state estimate, not an operator Loewner assertion. -/
theorem hilbert_xi_observable_residual {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (D : E →L[ℝ] G) (v : E) (q : ℝ)
    (hresidual : ‖hilbertKernelXi L v‖ ^ 2 ≤ q * ‖v‖ ^ 2) :
    ‖D (hilbertKernelXi L v)‖ ^ 2 ≤
      ‖D‖ ^ 2 * (q * ‖v‖ ^ 2) := by
  calc
    ‖D (hilbertKernelXi L v)‖ ^ 2 ≤
        (‖D‖ * ‖hilbertKernelXi L v‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (D.le_opNorm _)
    _ = ‖D‖ ^ 2 * ‖hilbertKernelXi L v‖ ^ 2 := by ring
    _ ≤ ‖D‖ ^ 2 * (q * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hresidual (sq_nonneg _)

/-- The same original-energy XI absorption returns control of any bounded
linear observation of the complete state. -/
theorem hilbert_xi_observable_return {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (D : E →L[ℝ] G) (v : E)
    (K q : ℝ) (hq : q < 1)
    (hnative : ‖hilbertNativeCurrency L v‖ ^ 2 ≤ K)
    (hresidual : ‖hilbertKernelXi L v‖ ^ 2 ≤ q * ‖v‖ ^ 2) :
    ‖D v‖ ^ 2 ≤ ‖D‖ ^ 2 * (K / (1 - q)) := by
  have hfull := hilbert_xi_absorption L v K q hq hnative hresidual
  calc
    ‖D v‖ ^ 2 ≤ (‖D‖ * ‖v‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (D.le_opNorm _)
    _ = ‖D‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ ‖D‖ ^ 2 * (K / (1 - q)) :=
      mul_le_mul_of_nonneg_left hfull (sq_nonneg _)

/-- A nonzero state completely hidden from the native probe is a direct
false-target control: it cannot satisfy a subunit XI residual fraction. -/
theorem nonzero_native_blind_forbids_subunit
    (L : E →L[ℝ] F) (v : E)
    (hv : L v = 0) (hne : v ≠ 0) (q : ℝ) (hq : q < 1) :
    ¬ ‖hilbertKernelXi L v‖ ^ 2 ≤ q * ‖v‖ ^ 2 := by
  have hvker : v ∈ L.ker := hv
  have hxi : hilbertKernelXi L v = v :=
    L.ker.starProjection_eq_self_iff.mpr hvker
  intro h
  rw [hxi] at h
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  nlinarith

section ObservableXi
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The identity-energy XI residual seen by any Hilbert target readout.
Unlike the original Schur formula, this kernel expression also makes
sense on infinite-dimensional Hilbert carriers. -/
def hilbertObservableXi (D : E →L[ℝ] G) (L : E →L[ℝ] F) : G →L[ℝ] G :=
  D ∘L hilbertKernelXi L ∘L D†

section FiniteObservableAgreement
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ G]

/-- The finite Schur XI for an arbitrary target readout is exactly the
Hilbert kernel residual transported to that target. -/
theorem xi_eq_hilbertObservableXi (D : E →L[ℝ] G) (L : E →L[ℝ] F) :
    xi D L = hilbertObservableXi D L := by
  rw [projection_identity]
  simp only [gram, residualMap, hilbertObservableXi, hilbertKernelXi,
    ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc L.ker.starProjection L.ker.starProjection,
    Submodule.starProjection_comp_starProjection_of_le le_rfl]

/-- The original-energy audit with identity energy agrees with that same
transported kernel XI for every finite target, not only the identity target. -/
theorem auditResidual_id_eq_hilbertObservableXi
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) :
    auditResidual (ContinuousLinearMap.id ℝ E) D L =
      hilbertObservableXi D L := by
  have hp : pinv (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    simpa using penrose_one (ContinuousLinearMap.id ℝ E)
  rw [← xi_eq_hilbertObservableXi D L]
  simp [auditResidual, auditCurrency, auditDecoder, auditCross, xi, gram,
    decoder, hp, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace E] in
/-- Every finite positive original-energy audit is the same Hilbert kernel
XI after the checked energy factorization, including singular Gram audits.
Finite-spend interpretation still requires null legality of the probes. -/
theorem auditResidual_eq_hilbertObservableXi_scaled
    (C : E →L[ℝ] E) (hC : C.IsPositive)
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) :
    auditResidual C D L =
      hilbertObservableXi ((energyFactor C hC).scaled D)
        ((energyFactor C hC).scaled L) := by
  rw [← (energyFactor C hC).scaled_residual D L]
  exact xi_eq_hilbertObservableXi _ _

end FiniteObservableAgreement
end ObservableXi

section FiniteAgreement
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- For the fixed identity target, finite-dimensional Schur XI is exactly
the Hilbert kernel projection used in the whole-state theorem. -/
theorem xi_id_eq_hilbertKernelXi (L : E →L[ℝ] F) :
    xi (ContinuousLinearMap.id ℝ E) L = hilbertKernelXi L := by
  rw [projection_identity]
  change gram L.ker.starProjection = L.ker.starProjection
  rw [gram, adjoint_projection]
  exact Submodule.starProjection_comp_starProjection_of_le le_rfl

/-- The original-energy XI audit residual, with identity energy and target,
agrees exactly with the fixed Hilbert kernel projection. -/
theorem auditResidual_id_eq_hilbertKernelXi (L : E →L[ℝ] F) :
    auditResidual (ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ E) L = hilbertKernelXi L := by
  have hp : pinv (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    simpa using penrose_one (ContinuousLinearMap.id ℝ E)
  rw [← xi_id_eq_hilbertKernelXi L]
  simp [auditResidual, auditCurrency, auditDecoder, auditCross, xi, gram,
    decoder, hp, ContinuousLinearMap.comp_assoc]

end FiniteAgreement

section Family

variable {I : Type*} {En Fn : I → Type*}
  [∀ i, NormedAddCommGroup (En i)]
  [∀ i, InnerProductSpace ℝ (En i)]
  [∀ i, CompleteSpace (En i)]
  [∀ i, NormedAddCommGroup (Fn i)]
  [∀ i, InnerProductSpace ℝ (Fn i)]

/-- One problem-independent strong closure condition on a family of actual
states and fixed linear native probes. Carriers may vary by observation.
The same subunit fraction must work for every accepted observation. -/
def SubunitKernelXiFamily (accepted : I → Prop)
    (L : ∀ i, En i →L[ℝ] Fn i) (state : ∀ i, En i) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ i, accepted i →
      ‖hilbertKernelXi (L i) (state i)‖ ^ 2 ≤ q * ‖state i‖ ^ 2

/-- The single family theorem consumes the supplied subunit XI closure and
an independently proved native budget. Its conclusion is a full-state bound
on every accepted observation. -/
theorem SubunitKernelXiFamily.full_bounds
    (accepted : I → Prop)
    (L : ∀ i, En i →L[ℝ] Fn i) (state : ∀ i, En i)
    (K : I → ℝ)
    (hc : SubunitKernelXiFamily accepted L state)
    (hnative : ∀ i, accepted i →
      ‖hilbertNativeCurrency (L i) (state i)‖ ^ 2 ≤ K i) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ i, accepted i → ‖state i‖ ^ 2 ≤ K i / (1 - q) := by
  obtain ⟨q, hq0, hq, hres⟩ := hc
  refine ⟨q, hq0, hq, ?_⟩
  intro i hi
  exact hilbert_xi_absorption (L i) (state i) (K i) q hq
    (hnative i hi) (hres i hi)

end Family
end SixBirdsNeedles.XiCore
