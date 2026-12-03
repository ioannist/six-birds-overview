import SurrogatePackaging.RelationPowers

/-! Phase 1 supplies only the inherited quotient transport core. Component reflection,
its universal property, and the topological branch remain Phase 2. Ownership: QAT-T13. -/
namespace SurrogatePackaging.Paper3

abbrev Component {X : Type} (T : Tolerance X) := QuotientAtlas.Tolerance.ExactQuotient T
abbrev componentProjection {X : Type} (T : Tolerance X) :=
  QuotientAtlas.Tolerance.exactRepairMap T

variable {X Y Z : Type} {T : Tolerance X} {S : Tolerance Y} {U : Tolerance Z}

def pathMap (f : ToleranceMap T S) {x y : X}
    (p : QuotientAtlas.Tolerance.Path T x y) :
    QuotientAtlas.Tolerance.Path S (f.toFun x) (f.toFun y) := by
  induction p with
  | refl x => exact QuotientAtlas.Tolerance.Path.refl _
  | edge h => exact QuotientAtlas.Tolerance.Path.edge (f.preserves h)
  | trans p q ihp ihq => exact QuotientAtlas.Tolerance.Path.trans ihp ihq

theorem exactRepairMap_preserves (f : ToleranceMap T S) {x y : X}
    (h : (QuotientAtlas.Tolerance.ExactRepair T).r x y) :
    (QuotientAtlas.Tolerance.ExactRepair S).r (f.toFun x) (f.toFun y) :=
  QuotientAtlas.Tolerance.path_implies_exactRepair
    (pathMap f (QuotientAtlas.Tolerance.exactRepair_implies_path h))

def componentMap (f : ToleranceMap T S) : Component T → Component S :=
  Quotient.lift (fun x => componentProjection S (f.toFun x))
    (fun _ _ h => Quotient.sound (exactRepairMap_preserves f h))

@[simp] theorem componentMap_on_representative (f : ToleranceMap T S) (x : X) :
    componentMap f (componentProjection T x) = componentProjection S (f.toFun x) := rfl

theorem componentProjection_surjective (T : Tolerance X) :
    Function.Surjective (componentProjection T) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  exact ⟨x,rfl⟩

theorem componentMap_id (T : Tolerance X) : componentMap (ToleranceMap.id T) = id := by
  funext c
  refine Quotient.inductionOn c ?_
  intro x
  rfl

theorem componentMap_comp (f : ToleranceMap T S) (g : ToleranceMap S U) :
    componentMap (ToleranceMap.comp f g) = (componentMap g) ∘ (componentMap f) := by
  funext c
  refine Quotient.inductionOn c ?_
  intro x
  rfl

theorem componentMap_respects_extensionality (f g : ToleranceMap T S)
    (h : ∀ x, f.toFun x = g.toFun x) : componentMap f = componentMap g := by
  rw [ToleranceMap.ext h]

/-- An existing transitivity hypothesis is retained; it is never manufactured. -/
theorem exact_recovery (T : Tolerance X) (ht : QuotientAtlas.Tolerance.IsTransitive T)
    (x y : X) : (QuotientAtlas.Tolerance.ExactRepair T).r x y ↔ T.r x y :=
  QuotientAtlas.Tolerance.QAT_T13_transitive_tolerance_recovered T ht x y

theorem connected_subsingleton (T : Tolerance X) (h : QuotientAtlas.Tolerance.Connected T) :
    Subsingleton (Component T) :=
  QuotientAtlas.Tolerance.QAT_T13_connected_tolerance_collapses T h

end SurrogatePackaging.Paper3
