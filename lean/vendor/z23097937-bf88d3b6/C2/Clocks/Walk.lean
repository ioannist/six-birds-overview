import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Signed clock equations, not directed physical communication channels.
The graph is the actual finite list of declared comparisons. -/
namespace C2.Clocks
universe u

structure Edge (V : Type u) where
  src : V
  dst : V
  weight : ℚ
  deriving DecidableEq, Repr

inductive Step {V : Type u} (g : List (Edge V)) : V → V → Type u where
  | forward (e : Edge V) (mem : e ∈ g) : Step g e.src e.dst
  | backward (e : Edge V) (mem : e ∈ g) : Step g e.dst e.src

def Step.weight {V} {g : List (Edge V)} {a b} : Step g a b → ℚ
  | .forward e _ => e.weight
  | .backward e _ => -e.weight

def Step.reverse {V} {g : List (Edge V)} {a b} : Step g a b → Step g b a
  | .forward e h => .backward e h
  | .backward e h => .forward e h

theorem Step.reverse_weight {V} {g : List (Edge V)} {a b} (s : Step g a b) :
    s.reverse.weight = -s.weight := by cases s <;> simp [reverse,weight]

inductive Walk {V : Type u} (g : List (Edge V)) : V → V → Type u where
  | nil (a : V) : Walk g a a
  | cons {a b c : V} (step : Step g a b) (tail : Walk g b c) : Walk g a c

def Walk.single {V} {g : List (Edge V)} {a b} (s : Step g a b) : Walk g a b :=
  .cons s (.nil b)

def Walk.weight {V} {g : List (Edge V)} {a b} : Walk g a b → ℚ
  | .nil _ => 0
  | .cons s w => s.weight + w.weight

def Walk.append {V} {g : List (Edge V)} {a b c} : Walk g a b → Walk g b c → Walk g a c
  | .nil _, w => w
  | .cons s w, v => .cons s (w.append v)

theorem Walk.weight_append {V} {g : List (Edge V)} {a b c}
    (w : Walk g a b) (v : Walk g b c) : (w.append v).weight = w.weight + v.weight := by
  induction w with
  | nil => simp [append,weight]
  | cons s w ih => simp [append,weight,ih,add_assoc]

def Walk.reverse {V} {g : List (Edge V)} {a b} : Walk g a b → Walk g b a
  | .nil a => .nil a
  | .cons s w => w.reverse.append (single s.reverse)

theorem Walk.weight_reverse {V} {g : List (Edge V)} {a b} (w : Walk g a b) :
    w.reverse.weight = -w.weight := by
  induction w with
  | nil => simp [reverse,weight]
  | cons s w ih => simp [reverse,weight_append,ih,s.reverse_weight,single,weight]

def Walk.retarget {V} {g : List (Edge V)} {a b c} (w : Walk g a b) (h : b=c) : Walk g a c :=
  h ▸ w

theorem Walk.weight_retarget {V} {g : List (Edge V)} {a b c}
    (w : Walk g a b) (h : b=c) : (w.retarget h).weight=w.weight := by cases h; rfl

def Walk.resrc {V} {g : List (Edge V)} {a b c} (w : Walk g a b) (h : c = a) : Walk g c b := by
  cases h
  exact w

theorem Walk.weight_resrc {V} {g : List (Edge V)} {a b c}
    (w : Walk g a b) (h : c = a) : (w.resrc h).weight = w.weight := by cases h; rfl

def Equations {V} (g : List (Edge V)) (p : V → ℚ) : Prop :=
  ∀ e, e ∈ g → p e.dst = p e.src + e.weight

theorem step_telescope {V} {g : List (Edge V)} {p : V → ℚ}
    (hp : Equations g p) {a b} (s : Step g a b) : p b = p a + s.weight := by
  cases s with
  | forward e h => exact hp e h
  | backward e h => have he:=hp e h; simp only [Step.weight]; linarith

theorem C2_T2_walk_telescope {V} {g : List (Edge V)} {p : V → ℚ}
    (hp : Equations g p) {a b} (w : Walk g a b) : p b = p a + w.weight := by
  induction w with
  | nil => simp [Walk.weight]
  | cons s w ih => have hs:=step_telescope hp s; simp only [Walk.weight]; linarith

theorem C2_T2_closed_walk_zero {V} {g : List (Edge V)} {p : V → ℚ}
    (hp : Equations g p) {a} (w : Walk g a a) : w.weight=0 := by
  have h:=C2_T2_walk_telescope hp w; linarith

structure Obstruction {V} (g : List (Edge V)) where
  base : V
  walk : Walk g base base
  nonzero : walk.weight ≠ 0

theorem C2_T2_obstruction_excludes {V} {g : List (Edge V)} (o : Obstruction g)
    (p : V → ℚ) : ¬ Equations g p := by
  intro hp; exact o.nonzero (C2_T2_closed_walk_zero hp o.walk)

theorem C2_T2_gauge_on_connected {V} {g : List (Edge V)} {p q : V → ℚ}
    (hp : Equations g p) (hq : Equations g q) {a b} (w : Walk g a b) :
    q b-p b=q a-p a := by
  have h1:=C2_T2_walk_telescope hp w
  have h2:=C2_T2_walk_telescope hq w
  linarith

theorem C2_T2_add_origin {V} {g : List (Edge V)} {p : V → ℚ}
    (hp : Equations g p) (k : ℚ) : Equations g (fun v=>p v+k) := by
  intro e he; have h:=hp e he; dsimp; linarith

end C2.Clocks
