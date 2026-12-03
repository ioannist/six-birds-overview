import SurrogatePackaging.AdditiveCompletion
import SurrogatePackaging.Components

namespace SurrogatePackaging.PathCompletion
noncomputable section
variable {X : Type} [Fintype X]

/-- A max-bounded walk gives a path in the original threshold relation. -/
theorem bounded_walk_path (d : Dissimilarity X) (e : Scale) (x : X) (l : List X)
    (h : cost .bottleneck d x l ≤ e.val) :
    QuotientAtlas.Tolerance.Path (d.threshold e) x (finish x l) := by
  induction l generalizing x with
  | nil => exact .refl x
  | cons y l ih =>
    have hh : d.dist x y ≤ e.val ∧ cost .bottleneck d y l ≤ e.val := max_le_iff.mp h
    exact .trans (.edge hh.1) (ih y hh.2)

/-- Re-express every P3 path as a bounded actual weighted vertex walk. -/
theorem path_bounded_walk (d : Dissimilarity X) (e : Scale) {x y : X}
    (p : QuotientAtlas.Tolerance.Path (d.threshold e) x y) :
    ∃ l, finish x l = y ∧ cost .bottleneck d x l ≤ e.val := by
  induction p with
  | refl x => exact ⟨[],rfl,e.property⟩
  | edge h =>
    refine ⟨[_],rfl,?_⟩
    change max _ 0 ≤ e.val
    exact max_le h e.property
  | trans p q ihp ihq =>
    obtain ⟨l,hl,hcl⟩ := ihp
    obtain ⟨r,hr,hcr⟩ := ihq
    refine ⟨l++r,?_,?_⟩
    · rw [finish_append,hl,hr]
    · rw [cost_append,hl]; exact max_le hcl hcr

theorem bottleneck_iff_path (d : Dissimilarity X) (e : Scale) (x y : X) :
    (bottleneck d).dist x y ≤ e.val ↔ QuotientAtlas.Tolerance.Path (d.threshold e) x y := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := distance_attained .bottleneck d x y
    have hl : cost .bottleneck d x p.val.val ≤ e.val := by simpa [hp] using h
    simpa [p.property.2] using bounded_walk_path d e x p.val.val hl
  · intro p
    obtain ⟨l,he,hc⟩ := path_bounded_walk d e p
    have h := le_trans (distance_le_walk .bottleneck d x l) hc
    simpa [he] using h

theorem bottleneck_iff_component (d : Dissimilarity X) (e : Scale) (x y : X) :
    (bottleneck d).dist x y ≤ e.val ↔
    componentProjection (d.threshold e) x = componentProjection (d.threshold e) y := by
  rw [bottleneck_iff_path]
  exact ⟨fun p => Quotient.sound (QuotientAtlas.Tolerance.path_implies_exactRepair p),
    fun h => QuotientAtlas.Tolerance.exactRepair_implies_path (Quotient.exact h)⟩

/-- Additive completion may add direct edges but preserves every component. -/
theorem additive_path_iff (d : Dissimilarity X) (e : Scale) (x y : X) :
    QuotientAtlas.Tolerance.Path ((additive d).threshold e) x y ↔
    QuotientAtlas.Tolerance.Path (d.threshold e) x y := by
  constructor
  · intro p
    induction p with
    | refl x => exact .refl x
    | edge h =>
      exact (bottleneck_iff_path d e _ _).mp (le_trans (bottleneck_le_additive d _ _) h)
    | trans p q hp hq => exact .trans hp hq
  · intro p
    exact Paper3.pathMap ((unitMap .additive d).atScale e) p

theorem bottleneck_path_iff (d : Dissimilarity X) (e : Scale) (x y : X) :
    QuotientAtlas.Tolerance.Path ((bottleneck d).threshold e) x y ↔
    QuotientAtlas.Tolerance.Path (d.threshold e) x y := by
  constructor
  · intro p
    induction p with
    | refl x => exact .refl x
    | edge h => exact (bottleneck_iff_path d e _ _).mp h
    | trans p q hp hq => exact .trans hp hq
  · intro p
    exact Paper3.pathMap ((unitMap .bottleneck d).atScale e) p

theorem completion_path_iff (m : Mode) (d : Dissimilarity X) (e : Scale) (x y : X) :
    QuotientAtlas.Tolerance.Path ((completion m d).threshold e) x y ↔
    QuotientAtlas.Tolerance.Path (d.threshold e) x y := by
  cases m
  · exact additive_path_iff d e x y
  · exact bottleneck_path_iff d e x y

/-- The two completions share zero classes, even when the raw zero tolerance
is nontransitive. The edge sum over a zero-edge path is zero. -/
theorem sum_zero_of_max_zero (d : Dissimilarity X) (x : X) (l : List X)
    (h : cost .bottleneck d x l = 0) : cost .additive d x l = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    have hh : d.dist x y ≤ 0 ∧ cost .bottleneck d y l ≤ 0 := max_le_iff.mp h.le
    have he := le_antisymm hh.1 (d.nonnegative x y)
    have ht := le_antisymm hh.2 (cost_nonnegative .bottleneck d y l)
    simp [cost,combine,he,ih y ht]

theorem common_zero_relation (d : Dissimilarity X) (x y : X) :
    (additive d).dist x y = 0 ↔ (bottleneck d).dist x y = 0 := by
  constructor
  · intro h
    have hu := bottleneck_le_additive d x y
    rw [h] at hu
    exact le_antisymm hu (distance_nonnegative .bottleneck d x y)
  · intro h
    obtain ⟨p,hp⟩ := distance_attained .bottleneck d x y
    have hz := sum_zero_of_max_zero d x p.val.val (hp.trans h)
    have hu := distance_le_walk .additive d x p.val.val
    rw [p.property.2,hz] at hu
    exact le_antisymm hu (distance_nonnegative .additive d x y)


theorem completion_zero_iff_component (m : Mode) (d : Dissimilarity X) (x y : X) :
    (completion m d).dist x y = 0 ↔
    componentProjection (d.threshold Scale.zero) x = componentProjection (d.threshold Scale.zero) y := by
  have hb : (bottleneck d).dist x y = 0 ↔
      componentProjection (d.threshold Scale.zero) x = componentProjection (d.threshold Scale.zero) y := by
    have h := bottleneck_iff_component d Scale.zero x y
    constructor
    · intro hz; exact h.mp (by simpa [hz,Scale.zero])
    · intro hc
      exact le_antisymm (h.mpr hc) (distance_nonnegative .bottleneck d x y)
  cases m
  · exact (common_zero_relation d x y).trans hb
  · exact hb

end
end SurrogatePackaging.PathCompletion
