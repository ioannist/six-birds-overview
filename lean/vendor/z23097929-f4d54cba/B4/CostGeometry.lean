import B4.Paths
import B4.StationarySummary
import ParetoGeometry.Paths.Cost

/-! Four-coordinate charges concern actual attempts: tariffs and interpreter work
are not a universal currency. All arithmetic is nonnegative componentwise. -/
namespace B4
namespace Charge

def LE (a b : Charge) : Prop := a.apparatus ≤ b.apparatus ∧
  a.authorization ≤ b.authorization ∧ a.work ≤ b.work ∧ a.reads ≤ b.reads
instance le_decidable (a b : Charge) : Decidable (LE a b) := by unfold LE; infer_instance

theorem le_refl (a : Charge) : LE a a := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
theorem le_trans {a b c : Charge} (h : LE a b) (g : LE b c) : LE a c :=
  ⟨Nat.le_trans h.1 g.1,Nat.le_trans h.2.1 g.2.1,
   Nat.le_trans h.2.2.1 g.2.2.1,Nat.le_trans h.2.2.2 g.2.2.2⟩
theorem le_antisymm {a b : Charge} (h : LE a b) (g : LE b a) : a=b := by
  cases a; cases b
  simp only [LE] at h g
  congr <;> omega

theorem add_isotone {a b c d : Charge} (h : LE a b) (g : LE c d) : LE (a.add c) (b.add d) :=
  ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add h.2.1 g.2.1,
   Nat.add_le_add h.2.2.1 g.2.2.1,Nat.add_le_add h.2.2.2 g.2.2.2⟩

def algebra : ParetoGeometry.CostAlgebra Charge where
  le := LE
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  unit := {}
  combine := add
  unit_left := zero_add
  unit_right := add_zero
  associative := add_assoc
  isotone := add_isotone

theorem nonnegative (a : Charge) : LE {} a :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
theorem le_add_right (a b : Charge) : LE a (a.add b) := by
  simpa using add_isotone (le_refl a) (nonnegative b)

theorem add_left_cancel (a b c : Charge) (h : a.add b = a.add c) : b=c := by
  cases a; cases b; cases c
  simp only [add,Charge.mk.injEq] at h
  congr <;> omega

end Charge

def edgeCharge {c : Context} {w : World} {s t : Session} (e : Edge c w s t) : Charge :=
  (attempt c w s.tick s.live e.request).charge

def pathCharge {c : Context} {w : World} {s t : Session} (p : Path c w s t) : Charge :=
  ParetoGeometry.Path.cost Charge.algebra edgeCharge p

theorem pathCharge_nil (c : Context) (w : World) (s : Session) :
    pathCharge (ParetoGeometry.Path.nil s : Path c w s s) = {} := rfl

theorem B4_T3_cost_append {c : Context} {w : World} {s m t : Session}
    (p : Path c w s m) (q : Path c w m t) :
    pathCharge (ParetoGeometry.Path.append p q) = (pathCharge p).add (pathCharge q) :=
  ParetoGeometry.Path.cost_append Charge.algebra edgeCharge p q

theorem eventSum_append (xs ys : List Event) : eventSum (xs++ys) = (eventSum xs).add (eventSum ys) := by
  induction xs with
  | nil => simp [eventSum]
  | cons e xs ih => simp only [List.cons_append,eventSum,ih,Charge.add_assoc]

theorem pathCharge_events {c : Context} {w : World} {s t : Session} (p : Path c w s t) :
    pathCharge p = eventSum (Path.events p) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (edgeCharge e).add (pathCharge p) = (edgeCharge e).add (eventSum (Path.events p))
    rw [ih]

theorem edge_incurred {c : Context} {w : World} {s t : Session} (e : Edge c w s t) :
    t.gross = s.gross.add (edgeCharge e) := by
  calc
    t.gross = (advance c w s e.request).gross :=
      (congrArg Session.gross e.boundary).symm
    _ = s.gross.add (edgeCharge e) := by simp [advance, e.ready, edgeCharge]

theorem B4_T3_incurred {c : Context} {w : World} {s t : Session} (p : Path c w s t) :
    t.gross = s.gross.add (pathCharge p) := by
  induction p with
  | nil => simp [pathCharge,ParetoGeometry.Path.cost,Charge.algebra]
  | cons e p ih =>
    rw [ih,edge_incurred e]
    exact Charge.add_assoc _ _ _

/-- Fixing the full historical endpoint fixes gross expenditure. Nontrivial
fronts therefore range over a goal predicate or a summary endpoint, not one
preselected final journal/cost record. -/
theorem same_full_endpoint_cost {c : Context} {w : World} {s t : Session}
    (p q : Path c w s t) : pathCharge p = pathCharge q := by
  exact Charge.add_left_cancel s.gross _ _ ((B4_T3_incurred p).symm.trans (B4_T3_incurred q))

namespace Stationary

def edgeCharge {c : Context} {w : World} {s t : Summary} (e : SummaryEdge c w s t) : Charge :=
  (attempt c w 0 (inflate s) e.request).charge

def pathCharge {c : Context} {w : World} {s t : Summary} (p : QPath c w s t) : Charge :=
  ParetoGeometry.Path.cost Charge.algebra edgeCharge p

theorem charge_append {c : Context} {w : World} {s m t : Summary}
    (p : QPath c w s m) (q : QPath c w m t) :
    pathCharge (ParetoGeometry.Path.append p q) = (pathCharge p).add (pathCharge q) :=
  ParetoGeometry.Path.cost_append Charge.algebra edgeCharge p q

theorem liftEdge_charge {c : Context} (h : AllReleased c.environment) {w : World}
    {q q' : Summary} (e : SummaryEdge c w q q') (s : Session)
    (hs : s.live = inflate q) (hf : s.fault=none) :
    B4.edgeCharge (liftEdge h e s hs hf) = edgeCharge e := by
  simp only [B4.edgeCharge,liftEdge,Edge.construct,edgeCharge]
  rw [hs,B4_T1_stationary c h w s.tick]

theorem B4_T3_lift_charge {c : Context} (h : AllReleased c.environment) {w : World}
    {q q' : Summary} (p : QPath c w q q') (s : Session)
    (hs : s.live = inflate q) (hf : s.fault=none) :
    B4.pathCharge (liftPath h p s hs hf).path = pathCharge p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    simp only [liftPath,B4.pathCharge,pathCharge,ParetoGeometry.Path.cost,Charge.algebra]
    rw [liftEdge_charge h e s hs hf]
    exact congrArg (fun z => (edgeCharge e).add z)
      (ih _ (liftEdge_endpoint h e s hs hf) (Edge.target_ready (liftEdge h e s hs hf)))

end Stationary
end B4
