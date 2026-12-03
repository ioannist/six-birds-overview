import SPT.ScheduledProtocolPath

namespace SPT

open Matrix

/-- Actual noncommuting phase kernels: reset false, then flip Bool. -/
def orderControlKernels (φ : Fin 2) : Matrix Bool Bool ℝ :=
  if φ = 0 then lensMatrix (fun _ : Bool => false) else lensMatrix Bool.not

theorem scheduled_order_control :
    (periodicProtocol 1 orderControlKernels ^ 2) (0,false) (0,true) = 1 ∧
      (orderControlKernels 1 * orderControlKernels 0) false true = 0 := by
  constructor
  · rw [periodicProtocol_full_period]
    norm_num [scheduledProduct,orderControlKernels,cyclicPhase,Matrix.mul_apply,
      lensMatrix,Fintype.sum_bool,Fin.add_def]
  · norm_num [orderControlKernels,Matrix.mul_apply,lensMatrix,Fintype.sum_bool]

/-- Every micro kernel is identity, yet the literal three-phase directed
    clock has an infinite FULL physical audit over a complete period. Both
    physical endpoints have the same initialized phase, so the singularity
    comes from reverse edges, not a missing terminal initial mass. -/
theorem identity_three_phase_physical_arrow_infinite :
    finitePathArrow 4 (markovPathWeight
      ((fun _ : Unit => (1 : ℝ)) ᵥ* phaseEncoding (X := Unit) (0 : Fin 3))
      (periodicProtocol 2 (fun _ => (1 : Matrix Unit Unit ℝ))) 3) = ⊤ := by
  apply finiteKL_of_not_supported
  intro hs
  let w : Fin 4 → Fin 3 × Unit := ![(0,()),(1,()),(2,()),(0,())]
  have hr : (markovPathWeight
      ((fun _ : Unit => (1 : ℝ)) ᵥ* phaseEncoding (X := Unit) (0 : Fin 3))
      (periodicProtocol 2 (fun _ => (1 : Matrix Unit Unit ℝ))) 3 ∘ pathReverse 4) w = 0 := by
    rw [Function.comp_apply,markovPathWeight_reverse]
    norm_num [w,Fin.prod_univ_succ,periodicProtocol,scheduledProtocol,cyclicPhase,
      Matrix.vecMul,dotProduct,phaseEncoding,lensMatrix,Fin.add_def]
  have hz := hs w hr
  norm_num [w,markovPathWeight,Fin.prod_univ_succ,periodicProtocol,scheduledProtocol,
    cyclicPhase,Matrix.vecMul,dotProduct,phaseEncoding,lensMatrix,Fin.add_def] at hz
  exact hz (by decide)

/-- The same complete-period physical law pushes to an actual zero source
    arrow. The clock's hidden physical arrow is not falsely erased by autonomy. -/
theorem identity_three_phase_observed_arrow_zero :
    finitePathArrow 2
      (finitePush (pathLens Prod.snd 2 ∘ temporalPath 3 1)
        (markovPathWeight
          ((fun _ : Unit => (1 : ℝ)) ᵥ* phaseEncoding (X := Unit) (0 : Fin 3))
          (periodicProtocol 2 (fun _ => (1 : Matrix Unit Unit ℝ))) 3)) = 0 := by
  have hp := periodicProtocol_physical_path_law 2
    (fun _ => (1 : Matrix Unit Unit ℝ)) (0 : Fin 3) (fun _ => (1 : ℝ)) 1
  rw [hp]
  have hprod : scheduledProduct (cyclicPhase 2)
      (fun _ => (1 : Matrix Unit Unit ℝ)) 0 3 = 1 := by
    simp [scheduledProduct]
  rw [hprod]
  exact detailedBalance_pathArrow_zero _ _ (by intro x; norm_num) stochastic_one
    (by intro a b; cases a; cases b; rfl) 1

end SPT
