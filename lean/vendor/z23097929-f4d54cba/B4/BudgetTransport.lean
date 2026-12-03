import B4.CostGeometry

/-! Actual connector paths are required. Identity is always permitted; a positive
connector produces a shifted budget, not a free quotient of prices. -/
namespace B4.BudgetTransport
open ParetoGeometry
universe u v
variable {S : Type u} {E : S → S → Type v}
variable (charge : ∀ {s t}, E s t → Charge)

def Affordable (s : S) (goal : S → Prop) (b : Charge) : Prop :=
  ∃ t, ∃ p : ParetoGeometry.Path E s t, goal t ∧ Charge.LE (Path.cost Charge.algebra charge p) b

/-- Prepending a connector pays for that actual connector. -/
theorem connector_shift {s s' : S} (r : ParetoGeometry.Path E s' s) (goal : S → Prop) (b : Charge) :
    Affordable (E:=E) charge s goal b →
      Affordable (E:=E) charge s' goal ((Path.cost Charge.algebra charge r).add b) := by
  rintro ⟨t,p,hg,hb⟩
  refine ⟨t,Path.append r p,hg,?_⟩
  rw [Path.cost_append]
  exact Charge.add_isotone (Charge.le_refl _) hb

theorem zero_connector {s s' : S} (r : ParetoGeometry.Path E s' s)
    (hr : Path.cost Charge.algebra charge r = {}) (goal : S → Prop) (b : Charge) :
    Affordable (E:=E) charge s goal b → Affordable (E:=E) charge s' goal b := by
  intro h
  have hc := connector_shift charge r goal b h
  simpa only [hr,Charge.zero_add] using hc

/-- Compare different terminal scopes only by actual zero-cost target paths. -/
def TargetCover (T U : S → Prop) : Prop :=
  ∀ t, T t → ∃ u, ∃ q : ParetoGeometry.Path E t u, U u ∧ Path.cost Charge.algebra charge q = {}

theorem transport_target (T U : S → Prop) (h : TargetCover (E:=E) charge T U) (s : S) (b : Charge) :
    Affordable (E:=E) charge s T b → Affordable (E:=E) charge s U b := by
  rintro ⟨t,p,ht,hb⟩
  obtain ⟨u,q,hu,hq⟩ := h t ht
  refine ⟨u,Path.append p q,hu,?_⟩
  rw [Path.cost_append, hq]
  change Charge.LE ((Path.cost Charge.algebra charge p).add {}) b
  simpa only [Charge.add_zero] using hb

theorem target_reflexive (T : S → Prop) : TargetCover (E:=E) charge T T := by
  intro t ht; exact ⟨t,.nil t,ht,rfl⟩

/-- Scoped repair: two source connectors AND terminal comparison covers. -/
theorem B4_T2_zero_transport {s s' : S} (toOld : ParetoGeometry.Path E s' s)
    (toNew : ParetoGeometry.Path E s s')
    (hOld : Path.cost Charge.algebra charge toOld = {})
    (hNew : Path.cost Charge.algebra charge toNew = {})
    (T U : S → Prop) (ht : TargetCover (E:=E) charge T U) (hu : TargetCover (E:=E) charge U T)
    (b : Charge) : Affordable (E:=E) charge s T b ↔ Affordable (E:=E) charge s' U b := by
  constructor
  · intro h; exact transport_target charge T U ht s' b (zero_connector charge toOld hOld T b h)
  · intro h; exact transport_target charge U T hu s b (zero_connector charge toNew hNew U b h)

theorem B4_T2_same_target {s s' : S} (toOld : ParetoGeometry.Path E s' s)
    (toNew : ParetoGeometry.Path E s s')
    (hOld : Path.cost Charge.algebra charge toOld = {})
    (hNew : Path.cost Charge.algebra charge toNew = {}) (T : S → Prop) (b : Charge) :
    Affordable (E:=E) charge s T b ↔ Affordable (E:=E) charge s' T b :=
  B4_T2_zero_transport charge toOld toNew hOld hNew T T
    (target_reflexive charge T) (target_reflexive charge T) b

end B4.BudgetTransport
