import AccessRank.Core
import Mathlib.Tactic

namespace AccessRank.General

/-- A nonzero selected square minor gives the lower matrix-rank gate. -/
theorem nonzero_minor_rank_lower {m n : Type}
    [Fintype m] [Fintype n] (B : Matrix m n ℚ)
    (r : ℕ) (rows : Fin r → m) (cols : Fin r → n)
    (hdet : (B.submatrix rows cols).det ≠ 0) :
    r ≤ B.rank := by
  classical
  have hminor : (B.submatrix rows cols).rank = r := by
    simpa using LinearIndependent.rank_matrix
      (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  have hc := Matrix.cRank_submatrix_le B rows cols
  have hfinite : B.cRank < Cardinal.aleph0 :=
    (B.cRank_le_card_width).trans_lt
      Cardinal.natCast_lt_aleph0
  have hnat := Cardinal.toNat_le_toNat hc hfinite
  simpa only [Matrix.cRank_toNat_eq_rank, hminor] using hnat

/-- T4.2: preserved column relations bound the rank of the perturbed
matrix. This is the exact dependence-class gate of D2-D10. -/
theorem dependence_upper_gate {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r]
    (A E : Matrix m n ℚ) (N : Matrix n r ℚ)
    (hpreserved : A + E ∈ DependenceClass N) :
    (A + E).rank ≤ Fintype.card n - N.rank := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hpreserved
  omega

/-- T4.3's rank sandwich once the selected perturbed minor has been
certified nonzero. -/
theorem exact_rank_of_nonzero_minor_and_dependence
    {m n q : Type} [Fintype m] [Fintype n] [Fintype q]
    (A E : Matrix m n ℚ) (N : Matrix n q ℚ)
    (r : ℕ) (rows : Fin r → m) (cols : Fin r → n)
    (hdet : ((A + E).submatrix rows cols).det ≠ 0)
    (hpreserved : A + E ∈ DependenceClass N)
    (hr : r = Fintype.card n - N.rank) :
    (A + E).rank = r := by
  have hl := nonzero_minor_rank_lower (A + E) r rows cols hdet
  have hu := dependence_upper_gate A E N hpreserved
  omega

end AccessRank.General
