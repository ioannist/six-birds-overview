import ParetoGeometry.Paths.Basic

namespace ParetoGeometry.Path
universe u v w
variable {S : Type u} {E : S → S → Type v} {C : Type w}

def cost (K : CostAlgebra C) (charge : ∀ {s t}, E s t → C)
    {s t : S} : Path E s t → C
  | .nil _ => K.unit
  | .cons e p => K.combine (charge e) (cost K charge p)

@[simp] theorem cost_append (K : CostAlgebra C)
    (charge : ∀ {s t}, E s t → C) {s t z : S}
    (p : Path E s t) (q : Path E t z) :
    cost K charge (append p q) = K.combine (cost K charge p) (cost K charge q) := by
  induction p with
  | nil => exact (K.unit_left _).symm
  | cons e p ih =>
    simp only [append, cost, ih]
    exact (K.associative _ _ _).symm

theorem append_cost_le (K : CostAlgebra C) (charge : ∀ {s t}, E s t → C)
    {s t z s' t' z' : S}
    (p : Path E s t) (q : Path E t z)
    (p' : Path E s' t') (q' : Path E t' z')
    (hp : K.le (cost K charge p') (cost K charge p))
    (hq : K.le (cost K charge q') (cost K charge q)) :
    K.le (cost K charge (append p' q')) (cost K charge (append p q)) := by
  simpa only [cost_append] using K.isotone hp hq

/-- A bridge is itself a typed charged path, never a zero-cost name match. -/
theorem charged_bridge (K : CostAlgebra C) (charge : ∀ {s t}, E s t → C)
    {s a b t : S} (p : Path E s a) (bridge : Path E a b) (q : Path E b t) :
    cost K charge (append (append p bridge) q) =
      K.combine (K.combine (cost K charge p) (cost K charge bridge)) (cost K charge q) := by
  simp only [cost_append]
end ParetoGeometry.Path
