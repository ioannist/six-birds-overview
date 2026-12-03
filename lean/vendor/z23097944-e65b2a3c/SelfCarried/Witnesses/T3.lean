import SelfCarried.Witnesses.W1

namespace SelfCarried.T3

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T3: admissible seeds must lie in the declared pool and reach the target. -/
def feasible (Q : Rules C R) (A T B : Finset C) : Prop :=
  B ⊆ A ∧ T ⊆ Q.reachFinset B

instance (Q : Rules C R) (A T B : Finset C) : Decidable (feasible Q A T B) :=
  inferInstanceAs (Decidable (B ⊆ A ∧ T ⊆ Q.reachFinset B))

instance (Q : Rules C R) (X : Finset C) : Decidable (Q.Siphon X) :=
  inferInstanceAs (Decidable (∀ r, Q.output r ∈ X → (Q.premises r ∩ X).Nonempty))

/-- D1-T3: inclusion-minimal feasible seeds, computed over all finite subsets. -/
def minimalSeeds (Q : Rules C R) (A T : Finset C) : Finset (Finset C) :=
  Finset.univ.filter (fun B => feasible Q A T B ∧
    ∀ D, D ⊂ B → ¬ feasible Q A T D)

/-- D1-T3: siphon hyperedges are intersections with the admissible seed pool. -/
def siphonEdges (Q : Rules C R) (A T : Finset C) : Finset (Finset C) :=
  (Finset.univ.filter (fun X => Q.Siphon X ∧ (X ∩ T).Nonempty)).image
    (fun X => X ∩ A)

/-- D1-T3: inclusion-minimal hitting sets of the siphon hypergraph. -/
def minimalTransversals (Q : Rules C R) (A T : Finset C) : Finset (Finset C) :=
  Finset.univ.filter (fun B => B ⊆ A ∧
    (∀ H ∈ siphonEdges Q A T, (B ∩ H).Nonempty) ∧
    ∀ D, D ⊂ B → D ⊆ A → ¬ ∀ H ∈ siphonEdges Q A T, (D ∩ H).Nonempty)

theorem T3_W1_minimal_seeds :
    minimalSeeds W1.Q W1.both W1.both = {{W1.Cap.a}, {W1.Cap.b}} := by decide

inductive Cap where | x | y | z | t deriving DecidableEq, Fintype
inductive Rule where | xy | zt deriving DecidableEq, Fintype
open Cap Rule

def Q : Rules Cap Rule where
  premises := fun | .xy => {x, y} | .zt => {z}
  output := fun _ => t
  realizer := fun | .xy => x | .zt => z

def pool : Finset Cap := {x, y, z}
def target : Finset Cap := {t}

theorem T3_two_premise_minimal_seeds :
    minimalSeeds Q pool target = {{x, y}, {z}} := by decide

theorem T3_two_premise_minimal_transversals :
    minimalTransversals Q pool target = {{x, y}, {z}} := by decide

/-- D1-T3.3 boundary: max-addition does not raise the price of a redundant seed. -/
theorem T3_max_addition_boundary :
    max (1 : Nat) 1 = 1 ∧ ¬ max (1 : Nat) 1 < 1 := by decide

namespace MaxBoundary

inductive Cap where | a | z deriving DecidableEq, Fintype

def Q : Rules Cap (Fin 0) where
  premises := Fin.elim0
  output := Fin.elim0
  realizer := Fin.elim0

def pool : Finset Cap := {Cap.a, Cap.z}
def target : Finset Cap := {Cap.a}

/-- The finite `max` aggregate of unit prices, with empty maximum zero. -/
def price (B : Finset Cap) : Nat := B.sup (fun _ => 1)

/-- One-dimensional Pareto efficiency among all feasible seeds. -/
def Efficient (B : Finset Cap) : Prop :=
  feasible Q pool target B ∧
  ∀ D ∈ (Finset.univ : Finset (Finset Cap)),
    feasible Q pool target D → ¬ price D < price B

instance (B : Finset Cap) : Decidable (Efficient B) :=
  inferInstanceAs (Decidable (feasible Q pool target B ∧
    ∀ D ∈ (Finset.univ : Finset (Finset Cap)),
      feasible Q pool target D → ¬ price D < price B))

theorem T3_1_both_max_seeds_efficient :
    Efficient {Cap.a} ∧ Efficient {Cap.a, Cap.z} ∧
    price {Cap.a} = 1 ∧ price {Cap.a, Cap.z} = 1 := by decide

theorem T3_1_max_pair_not_minimal :
    {Cap.a, Cap.z} ∉ minimalSeeds Q pool target := by decide

end MaxBoundary

end SelfCarried.T3
