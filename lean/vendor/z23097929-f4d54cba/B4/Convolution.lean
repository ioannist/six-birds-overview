import B4.FrontGeometry
import ParetoGeometry.Composition.Convolution

/-! Exact intermediate state precedes value marginalization. Reuses P13's
actual typed path convolution without assuming all marginal pairs compose. -/
namespace B4.CostComposition
open ParetoGeometry
universe u v
variable {S : Type u} {E : S → S → Type v}
variable (charge : ∀ {s t}, E s t → Charge)

abbrev Family := Composition.Family E
abbrev Attains (F : Composition.Family E) (s t : S) (c : Charge) :=
  Composition.Attains Charge.algebra charge F s t c

theorem B4_T3_convolution (F G : Composition.Family E) (s z : S) (c : Charge) :
    Attains charge (Composition.convolution F G) s z c ↔
    ∃ m a b, Attains charge F s m a ∧ Attains charge G m z b ∧ a.add b=c :=
  Composition.PG_T2_convolution Charge.algebra charge F G s z c

theorem associate (F G H : Composition.Family E) {s z : S} (p : ParetoGeometry.Path E s z) :
    Composition.convolution (Composition.convolution F G) H s z p ↔
    Composition.convolution F (Composition.convolution G H) s z p :=
  Composition.convolution_assoc F G H p

theorem left_unit (F : Composition.Family E) {s z : S} (p : ParetoGeometry.Path E s z) :
    Composition.convolution Composition.identities F s z p ↔ F s z p :=
  Composition.convolution_left_unit F p

theorem right_unit (F : Composition.Family E) {s z : S} (p : ParetoGeometry.Path E s z) :
    Composition.convolution F Composition.identities s z p ↔ F s z p :=
  Composition.convolution_right_unit F p

/-- Cofinality replacements keep their exact dependent endpoints. -/
def BoundaryBelow (F G : Composition.Family E) : Prop :=
  ∀ {s t}, ∀ p : ParetoGeometry.Path E s t, G s t p →
    ∃ q : ParetoGeometry.Path E s t, F s t q ∧
      Charge.LE (ParetoGeometry.Path.cost Charge.algebra charge q)
                (ParetoGeometry.Path.cost Charge.algebra charge p)

theorem B4_T3_boundary_normalization (F F' G G' : Composition.Family E)
    (hf : BoundaryBelow charge F' F) (hg : BoundaryBelow charge G' G) :
    BoundaryBelow charge (Composition.convolution F' G') (Composition.convolution F G) := by
  intro s t p hp
  rcases hp with ⟨m,a,b,ha,hb,he⟩
  obtain ⟨a',ha',hca⟩ := hf a ha
  obtain ⟨b',hb',hcb⟩ := hg b hb
  refine ⟨ParetoGeometry.Path.append a' b',⟨m,a',b',ha',hb',rfl⟩,?_⟩
  rw [← he,ParetoGeometry.Path.cost_append,ParetoGeometry.Path.cost_append]
  exact Charge.add_isotone hca hcb

/-- An actual bridge remains in the charged composition. -/
theorem bridge_cost {s a b t : S} (p : ParetoGeometry.Path E s a)
    (r : ParetoGeometry.Path E a b) (q : ParetoGeometry.Path E b t) :
    ParetoGeometry.Path.cost Charge.algebra charge (ParetoGeometry.Path.append (ParetoGeometry.Path.append p r) q) =
      ((ParetoGeometry.Path.cost Charge.algebra charge p).add
       (ParetoGeometry.Path.cost Charge.algebra charge r)).add
       (ParetoGeometry.Path.cost Charge.algebra charge q) :=
  ParetoGeometry.Path.charged_bridge Charge.algebra charge p r q

/-- Actual B4 session paths: a different session is not a free intermediate cast. -/
theorem full_convolution (c : Context) (w : World)
    (F G : Composition.Family (B4.Edge c w)) (s t : Session) (v : Charge) :
    Composition.Attains Charge.algebra B4.edgeCharge (Composition.convolution F G) s t v ↔
    ∃ m a b, Composition.Attains Charge.algebra B4.edgeCharge F s m a ∧
      Composition.Attains Charge.algebra B4.edgeCharge G m t b ∧ a.add b=v :=
  B4_T3_convolution B4.edgeCharge F G s t v

/-- This is indexed by the stationary summary whose exact lifting was proved. -/
theorem summary_convolution (c : Context) (w : World)
    (F G : Composition.Family (Stationary.SummaryEdge c w)) (s t : Stationary.Summary) (v : Charge) :
    Composition.Attains Charge.algebra Stationary.edgeCharge (Composition.convolution F G) s t v ↔
    ∃ m a b, Composition.Attains Charge.algebra Stationary.edgeCharge F s m a ∧
      Composition.Attains Charge.algebra Stationary.edgeCharge G m t b ∧ a.add b=v :=
  B4_T3_convolution Stationary.edgeCharge F G s t v

end B4.CostComposition
