import SixBirdsNeedles.MainCore.Packaged

/-! Original-energy adequacy and the complete transported membrane endpoint.
The output is a bound in the declared delivered response space, with an actual capacity supremum.
A stronger source-space conclusion requires a separate return estimate. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal
namespace SixBirdsNeedles.MainCore
open XiCore
variable {𝕜 E F G Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
local instance Dissolution_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Dissolution_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Dissolution_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance Dissolution_complete_Z : CompleteSpace Z := FiniteDimensional.complete 𝕜 Z

/-- The Schur decomposition is derived; no symmetry or pseudoinverse law is an extra input. -/
theorem audit_currency_decomposition (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    auditCurrency C D = auditDecoder C D L ∘L auditCurrency C L ∘L (auditDecoder C D L)† +
      auditResidual C D L :=
  XiCore.audit_currency_decomposition C hC D L

/-- Full factorization/kernel branch of the main-paper adequacy interface. -/
theorem adequacy_factorization (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (hD : NullLegal C D) (hL : NullLegal C L) :
    (auditResidual C D L = 0 ↔ ∃ A : F →L[𝕜] G, D = A ∘L L) ∧
    ((∃ A : F →L[𝕜] G, D = A ∘L L) ↔ L.ker ≤ D.ker) := by
  have h := audit_exact_adequacy C hC D L hD hL
  exact ⟨h.1.trans h.2.1, h.2.2⟩

/-- Pointwise transported endpoint from three explicit, independent budget inequalities. -/
theorem dissolving_budget (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (S : G →L[𝕜] Z)
    (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G) (Target : Z →L[𝕜] Z)
    (hL : Loewner (auditCurrency C L) Theta) (hXi : Loewner (auditResidual C D L) Omega)
    (htransport : Loewner
      (S ∘L (auditDecoder C D L ∘L Theta ∘L (auditDecoder C D L)† + Omega) ∘L S†) Target) :
    Loewner (S ∘L auditCurrency C D ∘L S†) Target := by
  intro z
  exact (loewner_congr (audit_promotion C hC D L Theta Omega hL hXi) S z).trans (htransport z)

/-- The transported estimate controls the actual variational capacity, not a point evaluation. -/
theorem delivered_capacity_bound (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (hD : NullLegal C D) (S : G →L[𝕜] Z)
    (Target : Z →L[𝕜] Z) (hbudget : Loewner (S ∘L auditCurrency C D ∘L S†) Target) (z : Z) :
    auditCapacity C (S ∘L D) z ≤ ENNReal.ofReal (RCLike.re ⟪z, Target z⟫_𝕜) := by
  have hlegal : NullLegal C (S ∘L D) := by
    intro x hx
    change S (D x) = 0
    rw [show D x = 0 from hD hx, map_zero]
  rw [capacity_eq_currency C hC _ hlegal]
  apply ENNReal.ofReal_le_ofReal
  simpa only [auditCurrency, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_assoc] using hbudget z

omit [FiniteDimensional 𝕜 Z] in
/-- A needle is strict excess at an accepted stage in the declared response space. -/
def PredictiveNeedle {J : Type*} (accepted : J → Prop) (K : J → Z →L[𝕜] Z)
    (Theta : Z →L[𝕜] Z) : Prop :=
  ∃ j, accepted j ∧ ∃ z, 0 < RCLike.re ⟪z, (K j - Theta) z⟫_𝕜

omit [FiniteDimensional 𝕜 Z] in
/-- The no-needle language is precisely the stagewise quadratic budget criterion. -/
theorem predictive_membrane_iff {J : Type*} (accepted : J → Prop)
    (K : J → Z →L[𝕜] Z) (Theta : Z →L[𝕜] Z) :
    (∀ j, accepted j → Loewner (K j) Theta) ↔ ¬ PredictiveNeedle accepted K Theta := by
  simp only [PredictiveNeedle, not_exists, not_and, ← budget_failure_iff, not_not]

section
variable {J : Type*} {En Fn Gn : J → Type*}
  [∀ j, NormedAddCommGroup (En j)] [∀ j, InnerProductSpace 𝕜 (En j)]
  [∀ j, FiniteDimensional 𝕜 (En j)]
  [∀ j, NormedAddCommGroup (Fn j)] [∀ j, InnerProductSpace 𝕜 (Fn j)]
  [∀ j, FiniteDimensional 𝕜 (Fn j)]
  [∀ j, NormedAddCommGroup (Gn j)] [∀ j, InnerProductSpace 𝕜 (Gn j)]
  [∀ j, FiniteDimensional 𝕜 (Gn j)]

/-- All branches of the layer-dissolving endpoint, allowing stage dimensions to vary.
Only accepted stages enter the supremum or the no-needle conclusion. -/
theorem layer_dissolving_master (accepted : J → Prop)
    (C : ∀ j, En j →L[𝕜] En j) (hC : ∀ j, (C j).IsPositive)
    (D : ∀ j, En j →L[𝕜] Gn j) (L : ∀ j, En j →L[𝕜] Fn j)
    (hD : ∀ j, NullLegal (C j) (D j))
    (S : ∀ j, Gn j →L[𝕜] Z) (Theta : ∀ j, Fn j →L[𝕜] Fn j)
    (Omega : ∀ j, Gn j →L[𝕜] Gn j) (Target : Z →L[𝕜] Z)
    (hL : ∀ j, accepted j → Loewner (auditCurrency (C j) (L j)) (Theta j))
    (hXi : ∀ j, accepted j → Loewner (auditResidual (C j) (D j) (L j)) (Omega j))
    (htransport : ∀ j, accepted j → Loewner
      (S j ∘L (auditDecoder (C j) (D j) (L j) ∘L Theta j ∘L
        (auditDecoder (C j) (D j) (L j))† + Omega j) ∘L (S j)†) Target) :
    (∀ j, accepted j → Loewner (S j ∘L auditCurrency (C j) (D j) ∘L (S j)†) Target) ∧
    (∀ z, (⨆ j : {j // accepted j}, auditCapacity (C j) (S j ∘L D j) z) ≤
      ENNReal.ofReal (RCLike.re ⟪z, Target z⟫_𝕜)) ∧
    ¬ PredictiveNeedle accepted (fun j => S j ∘L auditCurrency (C j) (D j) ∘L (S j)†) Target := by
  have hb : ∀ j, accepted j → Loewner (S j ∘L auditCurrency (C j) (D j) ∘L (S j)†) Target := by
    intro j hj
    exact dissolving_budget (C j) (hC j) (D j) (L j) (S j) (Theta j) (Omega j) Target
      (hL j hj) (hXi j hj) (htransport j hj)
  refine ⟨hb, ?_, (predictive_membrane_iff accepted _ Target).mp hb⟩
  intro z
  apply iSup_le
  intro j
  exact delivered_capacity_bound (C j) (hC j) (D j) (hD j) (S j) Target (hb j j.property) z

end
end SixBirdsNeedles.MainCore
