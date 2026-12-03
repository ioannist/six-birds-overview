import C2.Clocks.Forest

namespace C2.Clocks
universe u
variable {V : Type u} [DecidableEq V]

structure Solution (g : List (Edge V)) where
  forest : Forest g
  valid : Equations g forest.value

/-- Executable finite selection; proof fields are obtained from process. The
function does not accept a supplied Consistent/HasPotential certificate. -/
def solve (g : List (Edge V)) : Solution g ⊕ Obstruction g :=
  match process g g.attach (Forest.empty g) with
  | .inl o=>.inr o
  | .inr done=>.inl ⟨done.next,by
      intro e he
      exact (done.good ⟨e,he⟩ (by simp)).2⟩

def accepted (g : List (Edge V)) : Bool :=
  match solve g with | .inl _=>true | .inr _=>false

theorem C2_T2_solver_sound (g : List (Edge V)) (s : Solution g)
    (_h : solve g=.inl s) : Equations g s.forest.value := s.valid

theorem C2_T2_solver_negative (g : List (Edge V)) (o : Obstruction g)
    (_h : solve g=.inr o) : ¬ ∃ p, Equations g p := by
  rintro ⟨p,hp⟩; exact C2_T2_obstruction_excludes o p hp

theorem C2_T2_solver_complete (g : List (Edge V)) :
    accepted g=true ↔ ∃ p, Equations g p := by
  unfold accepted
  cases hs:solve g with
  | inl s => simp only [true_iff]; exact ⟨s.forest.value,s.valid⟩
  | inr o =>
    constructor
    · intro h; cases h
    · rintro ⟨p,hp⟩; exact False.elim (C2_T2_obstruction_excludes o p hp)

theorem C2_T2_cycle_criterion (g : List (Edge V)) :
    (∃ p, Equations g p) ↔ ∀ v (w : Walk g v v), w.weight=0 := by
  constructor
  · rintro ⟨p,hp⟩ v w; exact C2_T2_closed_walk_zero hp w
  · intro hz
    cases hs:solve g with
    | inl s=>exact ⟨s.forest.value,s.valid⟩
    | inr o=>exact False.elim (o.nonzero (hz o.base o.walk))

theorem C2_T2_solution_gauge (g : List (Edge V)) (s : Solution g)
    (q : V → ℚ) (hq : Equations g q) (v : V) :
    q v-s.forest.value v = q (s.forest.root v)-s.forest.value (s.forest.root v) :=
  C2_T2_gauge_on_connected s.valid hq (s.forest.path v)

/-- Finite equation checking, independent of the producer's control flow. -/
def checkPotential (g : List (Edge V)) (p : V → ℚ) : Bool :=
  g.all (fun e=>decide (p e.dst=p e.src+e.weight))

theorem C2_T2_check_potential_iff (g : List (Edge V)) (p : V → ℚ) :
    checkPotential g p=true ↔ Equations g p := by
  simp [checkPotential,List.all_eq_true,Equations]

/-- A typed walk already supplies endpoint/membership checking. Raw Python
edge-index parsing is separately checked, not presumed from this type. -/
def checkClosed {g : List (Edge V)} {v} (w : Walk g v v) : Bool := decide (w.weight≠0)

theorem C2_T2_check_closed_iff {g : List (Edge V)} {v} (w : Walk g v v) :
    checkClosed w=true ↔ w.weight≠0 := by simp [checkClosed]

end C2.Clocks
