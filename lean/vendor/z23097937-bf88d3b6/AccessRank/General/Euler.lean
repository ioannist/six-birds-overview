import AccessRank.Graph
import Mathlib.Tactic

namespace AccessRank.General

universe u v

/-- T3.2: Euler's identity for the actual D2-D7 graph cochain map,
independently of all edge transports. The additive form avoids subtraction
of natural dimensions. -/
theorem graph_euler_identity {Vert : Type u} {Edge : Type v}
    [Fintype Vert] [Fintype Edge]
    (G : OrientedGraph Vert Edge) (n : ℕ)
    (L : GraphLocalSystem G n) :
    Module.finrank ℚ L.H0 + n * Fintype.card Edge =
      Module.finrank ℚ L.H1 + n * Fintype.card Vert := by
  have h0 := LinearMap.finrank_range_add_finrank_ker L.delta
  have h1 := Submodule.finrank_quotient_add_finrank L.delta.range
  have hv : Module.finrank ℚ (Vert → Fin n → ℚ) =
      n * Fintype.card Vert := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  have he : Module.finrank ℚ (Edge → Fin n → ℚ) =
      n * Fintype.card Edge := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  change Module.finrank ℚ L.H1 + Module.finrank ℚ L.delta.range =
    Module.finrank ℚ (Edge → Fin n → ℚ) at h1
  change Module.finrank ℚ L.delta.range + Module.finrank ℚ L.H0 =
    Module.finrank ℚ (Vert → Fin n → ℚ) at h0
  omega

end AccessRank.General
