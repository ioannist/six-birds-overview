import B4.StationarySummary
import QuotientAtlas.Recurrence.Communication

/-! Actual-path reachability, and the partial order on communication classes.
P3 owns communication equivalence; B4 supplies the typed-path adapter and order.
No cost or history is quotiented by these definitions. -/
namespace B4.Enablement
open ParetoGeometry
open QuotientAtlas.Recurrence
universe u v
variable {S : Type u} (E : S → S → Type v)

def Step (s t : S) : Prop := Nonempty (E s t)
abbrev Reach (s t : S) := Reachable (Step E) s t
abbrev SameClass (s t : S) := Communicates (Step E) s t

theorem path_reaches {s t : S} (p : ParetoGeometry.Path E s t) : Reach E s t := by
  induction p with
  | nil s => exact .refl s
  | cons e p ih => exact reachable_trans (reachable_of_step ⟨e⟩) ih

theorem reaches_path {s t : S} (h : Reach E s t) : Nonempty (ParetoGeometry.Path E s t) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | tail h e ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨a⟩ := e
    exact ⟨ParetoGeometry.Path.append p (.cons a (.nil _))⟩

theorem reach_iff_path (s t : S) : Reach E s t ↔ Nonempty (ParetoGeometry.Path E s t) :=
  ⟨reaches_path E,fun ⟨p⟩ => path_reaches E p⟩

theorem reach_refl (s : S) : Reach E s s := .refl s

theorem reach_trans {s m t : S} : Reach E s m → Reach E m t → Reach E s t := reachable_trans

def setoid : Setoid S := communicationSetoid (Step E)
abbrev Class := Quotient (setoid E)
def classOf (s : S) : Class E := Quotient.mk (setoid E) s

/-- Existential representatives avoid an arbitrary choice of a canonical vertex. -/
def ClassLe (x y : Class E) : Prop :=
  ∃ s t, classOf E s = x ∧ classOf E t = y ∧ Reach E s t

theorem representatives {s s' t t' : S}
    (hs : SameClass E s s') (ht : SameClass E t t') :
    Reach E s t ↔ Reach E s' t' := by
  constructor
  · intro h; exact reach_trans E hs.2 (reach_trans E h ht.1)
  · intro h; exact reach_trans E hs.1 (reach_trans E h ht.2)

theorem classLe_mk (s t : S) : ClassLe E (classOf E s) (classOf E t) ↔ Reach E s t := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have hs : SameClass E a s := Quotient.exact ha
    have ht : SameClass E b t := Quotient.exact hb
    exact (representatives E hs ht).1 h
  · intro h; exact ⟨s,t,rfl,rfl,h⟩

theorem classLe_refl (x : Class E) : ClassLe E x x := by
  refine Quotient.inductionOn x ?_
  intro s
  exact (classLe_mk E s s).2 (reach_refl E s)

theorem classLe_trans {x y z : Class E}
    (h : ClassLe E x y) (g : ClassLe E y z) : ClassLe E x z := by
  rcases h with ⟨a,b,ha,hb,hab⟩
  rcases g with ⟨c,d,hc,hd,hcd⟩
  have hbc : SameClass E b c := Quotient.exact (hb.trans hc.symm)
  exact ⟨a,d,ha,hd,reach_trans E hab (reach_trans E hbc.1 hcd)⟩

theorem classLe_antisymm {x y : Class E}
    (h : ClassLe E x y) (g : ClassLe E y x) : x = y := by
  rcases h with ⟨a,b,ha,hb,hab⟩
  have hba : Reach E b a := (classLe_mk E b a).1 (by simpa only [ha,hb] using g)
  have he : classOf E a = classOf E b := Quotient.sound ⟨hab,hba⟩
  exact ha.symm.trans (he.trans hb)

/-- The explicit partial-order record. This is enablement, not a numerical cost. -/
def quotientOrder : ParetoGeometry.CostOrder (Class E) where
  le := ClassLe E
  refl := classLe_refl E
  trans := classLe_trans E
  antisymm := classLe_antisymm E

theorem B4_T2_quotient (s t : S) :
    classOf E s = classOf E t ↔ SameClass E s t :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

/-- Reachability is the least reflexive transitive relation containing every edge. -/
theorem reach_minimal (R : S → S → Prop) (rr : ∀ s, R s s)
    (rt : ∀ {s m t}, R s m → R m t → R s t)
    (re : ∀ {s t}, E s t → R s t) {s t : S} (h : Reach E s t) : R s t := by
  induction h with
  | refl => exact rr _
  | tail h e ih => obtain ⟨a⟩ := e; exact rt ih (re a)

end B4.Enablement
