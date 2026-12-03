import SixBirdsNeedles.MainCore.ProbeSelection

/-! Return of finite dictionary selection to the actual original-energy probes. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.MainCore
open XiCore
variable {E F G H ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance AuditSelection_complete_E : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance AuditSelection_complete_F : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance AuditSelection_complete_G : CompleteSpace G := FiniteDimensional.complete ℝ G
local instance AuditSelection_complete_H : CompleteSpace H := FiniteDimensional.complete ℝ H

/-- Scores are computed in constructed energy coordinates, but the output is an
index into the original dictionary, not an arbitrary normalized direction. -/
def auditGreedyIndex (C : E →L[ℝ] E) (hC : C.IsPositive)
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) : ι :=
  greedyIndex ((energyFactor C hC).scaled D) ((energyFactor C hC).scaled L)
    (fun i => (energyFactor C hC).scaled (M i)) s hs

theorem audit_greedy_contraction (C : E →L[ℝ] E) (hC : C.IsPositive)
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (γ : ℝ)
    (hcover : let Q := energyFactor C hC
      ∀ x ∈ (residualMap (Q.scaled D) (Q.scaled L))†.range,
        γ * ‖x‖ ^ 2 ≤ ∑ i ∈ s,
          ‖(residualMap (Q.scaled (M i)) (Q.scaled L)).kerᗮ.starProjection x‖ ^ 2) :
    auditGreedyIndex C hC D L M s hs ∈ s ∧
    LinearMap.trace ℝ G (auditResidual C D (joint L (M (auditGreedyIndex C hC D L M s hs)))).toLinearMap ≤
      (1 - γ / s.card) * LinearMap.trace ℝ G (auditResidual C D L).toLinearMap := by
  let Q := energyFactor C hC
  refine ⟨(greedy_mem_max (Q.scaled D) (Q.scaled L) (fun i => Q.scaled (M i)) s hs).1, ?_⟩
  have h := greedy_contraction (Q.scaled D) (Q.scaled L) (fun i => Q.scaled (M i)) s hs γ hcover
  simpa only [residualTrace, ← Q.scaled_joint, Q.scaled_residual] using h

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
/-- Dictionary membership preserves the supplied admissibility policy. -/
theorem audit_greedy_admissible (C : E →L[ℝ] E) (hC : C.IsPositive)
    (D : E →L[ℝ] G) (L : E →L[ℝ] F) (M : ι → E →L[ℝ] H)
    (s : Finset ι) (hs : s.Nonempty) (Allowed : (E →L[ℝ] H) → Prop)
    (hallowed : ∀ i ∈ s, Allowed (M i)) :
    Allowed (M (auditGreedyIndex C hC D L M s hs)) :=
  hallowed _ (greedy_mem_max _ _ _ s hs).1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
/-- Actual joint extensions preserve null legality when both original probes are legal. -/
theorem selected_joint_nullLegal (C : E →L[ℝ] E) (L : E →L[ℝ] F)
    (M : ι → E →L[ℝ] H) (s : Finset ι) (i : ι) (hi : i ∈ s)
    (hL : NullLegal C L) (hM : ∀ j ∈ s, NullLegal C (M j)) :
    NullLegal C (joint L (M i)) := by
  rw [NullLegal, ker_joint]
  exact le_inf hL (hM i hi)

end SixBirdsNeedles.MainCore
