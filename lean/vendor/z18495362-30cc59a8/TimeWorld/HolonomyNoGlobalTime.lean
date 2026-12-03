import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace TimeWorld

variable {V : Type} {G : Type} [AddCommGroup G]

theorem triangle_sum_of_potential (t : V → G) (u v w : V) :
    (t v - t u) + (t w - t v) + (t u - t w) = 0 := by
  abel

theorem no_global_potential_of_nonzero_triangle_holonomy
    (ω : V → V → G) (u v w : V)
    (h : ω u v + ω v w + ω w u ≠ 0) :
    ¬ ∃ t : V → G,
      ω u v = t v - t u ∧ ω v w = t w - t v ∧ ω w u = t u - t w := by
  intro hExists
  rcases hExists with ⟨t, huv, hvw, hwu⟩
  have : ω u v + ω v w + ω w u = 0 := by
    rw [huv, hvw, hwu]
    exact triangle_sum_of_potential t u v w
  exact h this

def pathSum (ω : V → V → G) (start : V) : List V → G
  | [] => 0
  | next :: rest => ω start next + pathSum ω next rest

def pathEndpoint (start : V) : List V → V
  | [] => start
  | next :: rest => pathEndpoint next rest

theorem potential_path_telescopes (t : V → G) (start : V) (visits : List V) :
    pathSum (fun u v => t v - t u) start visits =
      t (pathEndpoint start visits) - t start := by
  induction visits generalizing start with
  | nil => simp [pathSum, pathEndpoint]
  | cons next rest ih =>
    simp only [pathSum, pathEndpoint, ih]
    abel

theorem no_global_potential_of_nonzero_closed_path
    (ω : V → V → G) (start : V) (visits : List V)
    (hclosed : pathEndpoint start visits = start)
    (hhol : pathSum ω start visits ≠ 0) :
    ¬ ∃ t : V → G, ∀ u v, ω u v = t v - t u := by
  intro ⟨t, ht⟩
  have hω : ω = fun u v => t v - t u := by
    funext u v
    exact ht u v
  apply hhol
  rw [hω, potential_path_telescopes, hclosed]
  exact sub_self _

/-- Exact edge means for an equal mixture of even and odd phases. -/
def exampleOmega (u v : Fin 3) : Rat :=
  if u = 0 ∧ v = 1 then -(1 / 2 : Rat)
  else if u = 1 ∧ v = 2 then 1 else 0

theorem example_holonomy : exampleOmega 0 1 + exampleOmega 1 2 + exampleOmega 2 0 =
    (1 / 2 : Rat) := by
  norm_num [exampleOmega, Fin.ext_iff]

theorem example_no_global_potential :
    ¬ ∃ t : Fin 3 → Rat, ∀ u v, exampleOmega u v = t v - t u := by
  intro ⟨t, ht⟩
  have hnonzero : exampleOmega 0 1 + exampleOmega 1 2 + exampleOmega 2 0 ≠ 0 := by
    rw [example_holonomy]
    norm_num
  exact no_global_potential_of_nonzero_triangle_holonomy exampleOmega 0 1 2 hnonzero
    ⟨t, ht 0 1, ht 1 2, ht 2 0⟩

end TimeWorld
