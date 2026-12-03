import ParetoGeometry.Model

/-! Actual dependent paths. State equality, not equality of public names, types
composition. This module constructs no bounded-path optimizer. -/
namespace ParetoGeometry
universe u v w

inductive Path {S : Type u} (E : S → S → Type v) : S → S → Type (max u v) where
  | nil (s : S) : Path E s s
  | cons {s t z : S} (edge : E s t) (tail : Path E t z) : Path E s z

namespace Path
variable {S : Type u} {E : S → S → Type v}

def append {s t z : S} (p : Path E s t) (q : Path E t z) : Path E s z :=
  match p with
  | .nil _ => q
  | .cons e rest => .cons e (append rest q)

def length {s t : S} : Path E s t → Nat
  | .nil _ => 0
  | .cons _ rest => length rest + 1

@[simp] theorem nil_append {s t : S} (p : Path E s t) :
    append (.nil s) p = p := rfl

@[simp] theorem append_nil {s t : S} (p : Path E s t) :
    append p (.nil t) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [append, ih]

theorem append_assoc {s t z w : S}
    (p : Path E s t) (q : Path E t z) (r : Path E z w) :
    append (append p q) r = append p (append q r) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [append, ih]

@[simp] theorem length_append {s t z : S} (p : Path E s t) (q : Path E t z) :
    length (append p q) = length p + length q := by
  induction p with
  | nil => simp [append, length]
  | cons e p ih => simp only [append, length, ih]; omega

/-- The split returns actual subpaths whose chronological append is the input. -/
structure Split {s z : S} (p : Path E s z) (n : Nat) where
  middle : S
  before : Path E s middle
  after : Path E middle z
  before_length : length before = n
  reconstruct : append before after = p

def splitAt {s z : S} (p : Path E s z) (n : Nat) (h : n ≤ length p) : Split p n := by
  cases n with
  | zero => exact ⟨s, .nil s, p, rfl, rfl⟩
  | succ n =>
    cases p with
    | nil s => simp [length] at h
    | @cons s t z e p =>
      have hn : n ≤ length p := by simp only [length] at h; omega
      let d := splitAt p n hn
      exact ⟨d.middle, .cons e d.before, d.after,
        by simp only [length, d.before_length],
        by simp only [append, d.reconstruct]⟩
termination_by length p
decreasing_by simp_all [length]

/-- Identity paths add no new events; an initial ledger is supplied separately. -/
def events {Event : Type w} (charge : ∀ {s t}, E s t → List Event)
    {s t : S} : Path E s t → List Event
  | .nil _ => []
  | .cons e p => charge e ++ events charge p

theorem events_append {Event : Type w}
    (charge : ∀ {s t}, E s t → List Event) {s t z : S}
    (p : Path E s t) (q : Path E t z) :
    events charge (append p q) = events charge p ++ events charge q := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [append, events, ih, List.append_assoc]

def history {Event : Type w} (charge : ∀ {s t}, E s t → List Event)
    (initial : List Event) {s t : S} (p : Path E s t) : List Event :=
  initial ++ events charge p

@[simp] theorem history_nil {Event : Type w}
    (charge : ∀ {s t}, E s t → List Event) (initial : List Event) (s : S) :
    history charge initial (Path.nil (E := E) s) = initial := by simp [history, events]

theorem history_append {Event : Type w}
    (charge : ∀ {s t}, E s t → List Event) (initial : List Event)
    {s t z : S} (p : Path E s t) (q : Path E t z) :
    history charge initial (append p q) = history charge initial p ++ events charge q := by
  simp only [history, events_append, List.append_assoc]

/-- PG-T1.path: the two nontrivial fold/identity laws are actual inductions. -/
theorem PG_T1_path {s t z w : S}
    (p : Path E s t) (q : Path E t z) (r : Path E z w) :
    append (append p q) r = append p (append q r) ∧
    length (append p q) = length p + length q :=
  ⟨append_assoc p q r, length_append p q⟩
end Path
end ParetoGeometry
