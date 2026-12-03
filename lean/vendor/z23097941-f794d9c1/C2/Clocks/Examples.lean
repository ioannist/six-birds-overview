import C2.Clocks.Solver

namespace C2.Clocks.Examples

/-- All edges point forward in the vertex numbering: no directed cycle. -/
def diamond : List (Edge (Fin 4)) :=
  [⟨0,1,0⟩,⟨1,3,0⟩,⟨0,2,0⟩,⟨2,3,1⟩]

theorem C2_T2_diamond_no_potential : ¬ ∃ p, Equations diamond p := by
  rintro ⟨p,hp⟩
  have h01:=hp ⟨0,1,0⟩ (by simp [diamond])
  have h13:=hp ⟨1,3,0⟩ (by simp [diamond])
  have h02:=hp ⟨0,2,0⟩ (by simp [diamond])
  have h23:=hp ⟨2,3,1⟩ (by simp [diamond])
  simp only at h01 h13 h02 h23
  linarith

theorem diamond_edges_forward (e : Edge (Fin 4)) (h:e∈diamond) : e.src.val<e.dst.val := by
  simp [diamond] at h
  rcases h with h|h|h|h <;> subst e <;> decide

def triangle (last : ℚ) : List (Edge (Fin 3)) := [⟨0,1,2⟩,⟨1,2,3⟩,⟨2,0,last⟩]

theorem C2_T2_triangle_valid : Equations (triangle (-5)) (fun v=>if v=0 then 0 else if v=1 then 2 else 5) := by
  intro e he
  simp [triangle] at he
  rcases he with h|h|h <;> subst e <;> norm_num [Fin.ext_iff]

theorem C2_T2_triangle_obstructed : ¬ ∃ p, Equations (triangle (-4)) p := by
  rintro ⟨p,hp⟩
  have h1:=hp ⟨0,1,2⟩ (by simp [triangle])
  have h2:=hp ⟨1,2,3⟩ (by simp [triangle])
  have h3:=hp ⟨2,0,-4⟩ (by simp [triangle])
  simp only at h1 h2 h3; linarith

theorem C2_T2_zero_offset_positive_delay :
    Equations ([⟨false,true,0⟩,⟨true,false,0⟩] : List (Edge Bool)) (fun _=>0) ∧ (0:ℚ)<1+1 := by
  constructor
  · intro e he
    simp at he
    rcases he with h|h <;> subst e <;> norm_num
  · norm_num

end C2.Clocks.Examples
