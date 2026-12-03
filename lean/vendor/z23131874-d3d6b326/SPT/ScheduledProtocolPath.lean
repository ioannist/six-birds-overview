import SPT.ScheduledProtocol
import SPT.CanonicalOperatorPath
import SPT.TemporalPath

namespace SPT

open Matrix
universe u v
variable {X : Type u} {Φ : Type v}

/-- Actual point encoding at the declared initial phase. -/
def phaseEncoding [DecidableEq X] [DecidableEq Φ] (φ : Φ) : Matrix X (Φ × X) ℝ :=
  lensMatrix (fun x => (φ,x))

def phaseProfile [DecidableEq Φ] (φ : Φ) : Φ × X → ℝ :=
  fun z => if z.1 = φ then 1 else 0

theorem phaseProfile_fiber_total [Fintype X] [Fintype Φ] [DecidableEq X] [DecidableEq Φ]
    (φ : Φ) (x : X) : finitePush Prod.snd (phaseProfile φ) x = 1 := by
  simp only [finitePush,Finset.sum_filter,Fintype.sum_prod_type,phaseProfile]
  simp

theorem phaseEncoding_eq_destination [DecidableEq X] [DecidableEq Φ] (φ : Φ) :
    phaseEncoding (X := X) φ = destinationEncoding Prod.snd (phaseProfile φ) := by
  ext x ⟨ψ,y⟩
  by_cases hφ : ψ = φ <;> by_cases hx : y = x <;>
    simp [phaseEncoding,lensMatrix,destinationEncoding,phaseProfile,hφ,hx] <;> aesop

/-- The canonical phase encoding propagates to the ACTUAL reached phase,
    with the chronological product. This is a derived rectangular matrix
    identity, not a supplied simulation or observed-law premise. -/
theorem phaseEncoding_scheduled_power [Fintype X] [Fintype Φ]
    [DecidableEq X] [DecidableEq Φ]
    (next : Φ → Φ) (K : Φ → Matrix X X ℝ) (φ : Φ) (T : ℕ) :
    phaseEncoding φ * scheduledProtocol next K ^ T =
      scheduledProduct next K φ T * phaseEncoding (next^[T] φ) := by
  ext x ⟨ψ,y⟩
  by_cases hp : next^[T] φ = ψ <;>
    simp [phaseEncoding,lensMatrix,Matrix.mul_apply,scheduledProtocol_power,Prod.mk.injEq,hp]

theorem phaseEncoding_periodic_return [Fintype X] [DecidableEq X]
    (k : ℕ) (K : Fin (k + 1) → Matrix X X ℝ) (φ : Fin (k + 1)) :
    phaseEncoding φ * periodicProtocol k K ^ (k + 1) =
      scheduledProduct (cyclicPhase k) K φ (k + 1) * phaseEncoding φ := by
  rw [periodicProtocol,phaseEncoding_scheduled_power,cyclicPhase_full_period]

/-- COMPLETE joint period-boundary law at the actual phase-point encoding.
    Global state-readout lumpability is unnecessary and generally false:
    other starting phases can have different chronological products. -/
theorem periodicProtocol_block_path_law [Fintype X] [DecidableEq X]
    (k : ℕ) (K : Fin (k + 1) → Matrix X X ℝ) (φ : Fin (k + 1))
    (ρ : X → ℝ) (T : ℕ) :
    finitePush (pathLens Prod.snd (T + 1))
      (markovPathWeight (ρ ᵥ* phaseEncoding φ) (periodicProtocol k K ^ (k + 1)) T) =
        markovPathWeight ρ (scheduledProduct (cyclicPhase k) K φ (k + 1)) T := by
  have hreturn : ∀ _ : Unit,
      destinationEncoding Prod.snd (phaseProfile φ) * periodicProtocol k K ^ (k + 1) =
        scheduledProduct (cyclicPhase k) K φ (k + 1) *
          destinationEncoding Prod.snd (phaseProfile φ) := by
    intro o
    rw [← phaseEncoding_eq_destination]
    exact phaseEncoding_periodic_return k K φ
  have hp := canonical_operator_current_path_law Prod.snd (phaseProfile φ)
    (phaseProfile_fiber_total φ)
    (fun _ : Unit => scheduledProduct (cyclicPhase k) K φ (k + 1))
    (fun _ : Unit => periodicProtocol k K ^ (k + 1)) hreturn ρ (List.replicate T ())
  simp only [operatorPathWeight_constant] at hp
  rw [List.length_replicate] at hp
  simpa only [← phaseEncoding_eq_destination] using hp

/-- The boundary law is the true temporal/state pushforward of the complete
    physical path products, not a Markov closure fitted to a macro process. -/
theorem periodicProtocol_physical_path_law [Fintype X] [DecidableEq X]
    (k : ℕ) (K : Fin (k + 1) → Matrix X X ℝ) (φ : Fin (k + 1))
    (ρ : X → ℝ) (T : ℕ) :
    finitePush (pathLens Prod.snd (T + 1) ∘ temporalPath (k + 1) T)
      (markovPathWeight (ρ ᵥ* phaseEncoding φ) (periodicProtocol k K) (T * (k + 1))) =
        markovPathWeight ρ (scheduledProduct (cyclicPhase k) K φ (k + 1)) T := by
  rw [markov_temporal_observed_path_law,periodicProtocol_block_path_law]

/-- Matched-clock reversal DPI for the actual scheduled period law. It
    includes infinity and shows that faithfully adding phase cannot erase
    the observed arrow. No detailed balance or stationary law is assumed. -/
theorem periodicProtocol_physical_path_arrow [Fintype X] [DecidableEq X]
    (k : ℕ) (K : Fin (k + 1) → Matrix X X ℝ) (hK : ∀ φ, Stochastic (K φ))
    (φ : Fin (k + 1)) (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (T : ℕ) :
    finitePathArrow (T + 1)
      (markovPathWeight ρ (scheduledProduct (cyclicPhase k) K φ (k + 1)) T) ≤
        finitePathArrow (T * (k + 1) + 1)
          (markovPathWeight (ρ ᵥ* phaseEncoding φ) (periodicProtocol k K) (T * (k + 1))) := by
  have hR := scheduledProtocol_stochastic (cyclicPhase k) K hK
  have hi : ∀ z, 0 ≤ (ρ ᵥ* phaseEncoding φ) z := by
    intro z
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hρ x)
      ((lensMatrix_stochastic (fun x => (φ,x))).1 x z))
  calc
    _ = finitePathArrow (T + 1) (finitePush (pathLens Prod.snd (T + 1))
        (markovPathWeight (ρ ᵥ* phaseEncoding φ) (periodicProtocol k K ^ (k + 1)) T)) := by
          rw [periodicProtocol_block_path_law]
    _ ≤ finitePathArrow (T + 1)
        (markovPathWeight (ρ ᵥ* phaseEncoding φ) (periodicProtocol k K ^ (k + 1)) T) :=
      markovPathArrow_data_processing Prod.snd _ _ T hi (stochastic_pow hR (k + 1))
    _ ≤ _ := markov_temporal_path_arrow _ _ (k + 1) T hi hR.1

end SPT
