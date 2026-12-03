import ParetoGeometry.Paths.Cost
import ParetoGeometry.Front.Completeness

namespace ParetoGeometry.Composition
universe u v w x
variable {S : Type u} {E : S → S → Type v} {C : Type w}

abbrev Family (E : S → S → Type v) := ∀ s t, Path E s t → Prop

def convolution (F G : Family E) : Family E := fun s z p =>
  ∃ t, ∃ a : Path E s t, ∃ b : Path E t z,
    F s t a ∧ G t z b ∧ Path.append a b = p

def identities : Family E := fun _ _ p => p.length = 0

theorem convolution_assoc (F G H : Family E) {s z : S} (p : Path E s z) :
    convolution (convolution F G) H s z p ↔
      convolution F (convolution G H) s z p := by
  constructor
  · rintro ⟨v,ab,c,⟨m,a,b,ha,hb,hab⟩,hc,he⟩
    refine ⟨m,a,Path.append b c,ha,⟨v,b,c,hb,hc,rfl⟩,?_⟩
    rw [← Path.append_assoc,hab]
    exact he
  · rintro ⟨m,a,bc,ha,⟨v,b,c,hb,hc,hbc⟩,he⟩
    refine ⟨v,Path.append a b,c,⟨m,a,b,ha,hb,rfl⟩,hc,?_⟩
    rw [Path.append_assoc,hbc]
    exact he

theorem convolution_left_unit (F : Family E) {s z : S} (p : Path E s z) :
    convolution identities F s z p ↔ F s z p := by
  constructor
  · rintro ⟨t,a,b,ha,hb,he⟩
    cases a with
    | nil =>
      have he' : b = p := he
      exact he' ▸ hb
    | cons e q => simp [identities,Path.length] at ha
  · intro h
    exact ⟨s,.nil s,p,rfl,h,rfl⟩

theorem convolution_right_unit (F : Family E) {s z : S} (p : Path E s z) :
    convolution F identities s z p ↔ F s z p := by
  constructor
  · rintro ⟨t,a,b,ha,hb,he⟩
    cases b with
    | nil =>
      have he' : a = p := by simpa only [Path.append_nil] using he
      exact he' ▸ ha
    | cons e q => simp [identities,Path.length] at hb
  · intro h
    exact ⟨z,p,.nil z,h,rfl,Path.append_nil p⟩

def Attains (K : CostAlgebra C) (charge : ∀ {s t}, E s t → C)
    (F : Family E) (s t : S) (c : C) : Prop :=
  ∃ p, F s t p ∧ Path.cost K charge p = c

/-- A union over actual common middle states, not a Cartesian product of marginal costs. -/
theorem PG_T2_convolution (K : CostAlgebra C)
    (charge : ∀ {s t}, E s t → C) (F G : Family E) (s z : S) (c : C) :
    Attains K charge (convolution F G) s z c ↔
      ∃ t a b, Attains K charge F s t a ∧ Attains K charge G t z b ∧
        K.combine a b = c := by
  constructor
  · rintro ⟨p,⟨t,q,r,hq,hr,hp⟩,hc⟩
    refine ⟨t,Path.cost K charge q,Path.cost K charge r,⟨q,hq,rfl⟩,⟨r,hr,rfl⟩,?_⟩
    rw [← Path.cost_append,hp]
    exact hc
  · rintro ⟨t,a,b,⟨p,hp,ha⟩,⟨q,hq,hb⟩,hc⟩
    refine ⟨Path.append p q,⟨t,p,q,hp,hq,rfl⟩,?_⟩
    simpa only [Path.cost_append,ha,hb] using hc

/-- This list enumerates only typed composable pairs. It is not the Phase-3
bounded path dynamic program. Parallel path identities are not deduplicated. -/
def composeCatalog (states : FiniteEnumeration S) {s z : S}
    (left : ∀ t, List (Path E s t)) (right : ∀ t, List (Path E t z)) :
    List (Path E s z) :=
  states.values.flatMap fun t => (left t).flatMap fun p =>
    (right t).map fun q => Path.append p q

theorem composeCatalog_spec (states : FiniteEnumeration S) {s z : S}
    (left : ∀ t, List (Path E s t)) (right : ∀ t, List (Path E t z))
    (p : Path E s z) :
    p ∈ composeCatalog states left right ↔
      ∃ t, ∃ a ∈ left t, ∃ b ∈ right t, Path.append a b = p := by
  simp only [composeCatalog,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨t,_,a,ha,b,hb,he⟩
    exact ⟨t,a,ha,b,hb,he⟩
  · rintro ⟨t,a,ha,b,hb,he⟩
    exact ⟨t,states.covers t,a,ha,b,hb,he⟩

/-- Generic marginal-cost formulation makes the extra all-pairs gate visible. -/
def CompatibleValue {A : Type u} {B : Type v} (K : CostAlgebra C)
    (ca : A → C) (cb : B → C) (P : A → Prop) (Q : B → Prop)
    (compatible : A → B → Prop) (c : C) : Prop :=
  ∃ a b, P a ∧ Q b ∧ compatible a b ∧ K.combine (ca a) (cb b) = c

theorem full_minkowski_of_total_compatibility {A : Type u} {B : Type v}
    (K : CostAlgebra C) (ca : A → C) (cb : B → C)
    (P : A → Prop) (Q : B → Prop) (compatible : A → B → Prop)
    (h : ∀ a b, P a → Q b → compatible a b) (c : C) :
    CompatibleValue K ca cb P Q compatible c ↔
      ∃ a b, P a ∧ Q b ∧ K.combine (ca a) (cb b) = c := by
  constructor
  · rintro ⟨a,b,ha,hb,_,hc⟩; exact ⟨a,b,ha,hb,hc⟩
  · rintro ⟨a,b,ha,hb,hc⟩; exact ⟨a,b,ha,hb,h a b ha hb,hc⟩

/-- Cartesian theorem: use only after establishing common-middle compatibility.
The actual pair remains the candidate; equal-price pairs remain distinct. -/
def pairContext {A : Type u} {B : Type v}
    (K : CostAlgebra C) (D : CandidateContext A C) (F : CandidateContext B C) :
    CandidateContext (A × B) C where
  valid := fun p => D.Feasible p.1 ∧ F.Feasible p.2
  defined := fun _ => True
  goal := fun _ => True
  cost := fun p => K.combine (D.cost p.1) (F.cost p.2)

def pairCatalog {A : Type u} {B : Type v} (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun a => ys.map fun b => (a,b)

theorem cartesian_cost_cofinal {A : Type u} {B : Type v}
    (K : CostAlgebra C) (D : CandidateContext A C) (F : CandidateContext B C)
    (xs : List A) (ys : List B)
    (hx : Front.CostCofinal K.toCostOrder D xs)
    (hy : Front.CostCofinal K.toCostOrder F ys) :
    Front.CostCofinal K.toCostOrder (pairContext K D F) (pairCatalog xs ys) := by
  rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,_,_⟩
  obtain ⟨a',ha',hca⟩ := hx a ha
  obtain ⟨b',hb',hcb⟩ := hy b hb
  refine ⟨(a',b'),⟨?_,⟨ha'.2,hb'.2⟩,True.intro,True.intro⟩,K.isotone hca hcb⟩
  exact List.mem_flatMap.mpr ⟨a',ha'.1,List.mem_map.mpr ⟨b',hb'.1,rfl⟩⟩

theorem cartesian_normalization_budgets {A : Type u} {B : Type v}
    (K : CostAlgebra C) (D : CandidateContext A C) (F : CandidateContext B C)
    (xs : List A) (ys : List B)
    (hx : Front.CostCofinal K.toCostOrder D xs)
    (hy : Front.CostCofinal K.toCostOrder F ys) (budget : C) :
    Front.Budgets K.toCostOrder (pairContext K D F) (pairCatalog xs ys) budget ↔
    Front.SemanticBudgets K.toCostOrder (pairContext K D F) budget :=
  Front.cofinal_budget_iff K.toCostOrder _ _ (cartesian_cost_cofinal K D F xs ys hx hy) budget

end ParetoGeometry.Composition
