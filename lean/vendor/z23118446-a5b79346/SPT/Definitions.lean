import Mathlib

namespace SPT

universe u

noncomputable section

def cellFrac {J : Type} (Cell : J → Type) [∀ j, Fintype (Cell j)] (j : J) : ℝ :=
  1 / (Fintype.card (Cell j) : ℝ)

def conc
    {J : Type}
    (H : J → Type u)
    [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)]
    (Cell : J → Type)
    [∀ j, Fintype (Cell j)]
    [∀ j, DecidableEq (Cell j)]
    [∀ j, Nonempty (Cell j)]
    (Pcell : ∀ j, Cell j → (H j →ₗ[ℝ] H j))
    (j : J)
    (v : H j) : ℝ :=
  if ‖v‖ = 0 then
    0
  else
    Finset.sup'
      (s := (Finset.univ : Finset (Cell j)))
      Finset.univ_nonempty
      (fun c => ‖Pcell j c v‖ ^ (2 : Nat) / ‖v‖ ^ (2 : Nat))

def kappa
    {J : Type}
    (H : J → Type u)
    [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)]
    (Cell : J → Type)
    [∀ j, Fintype (Cell j)]
    [∀ j, DecidableEq (Cell j)]
    [∀ j, Nonempty (Cell j)]
    (Pcell : ∀ j, Cell j → (H j →ₗ[ℝ] H j))
    (j : J)
    (v : H j) : ℝ :=
  conc (H := H) (Cell := Cell) Pcell j v / cellFrac Cell j

def SPTLegal
    {J : Type}
    (H : J → Type u)
    [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)]
    (Cell : J → Type)
    [∀ j, Fintype (Cell j)]
    [∀ j, DecidableEq (Cell j)]
    [∀ j, Nonempty (Cell j)]
    (Pcell : ∀ j, Cell j → (H j →ₗ[ℝ] H j))
    (K : ℝ)
    (u : ∀ j, H j) : Prop :=
  ∀ j, u j ≠ 0 → kappa (H := H) (Cell := Cell) Pcell j (u j) ≤ K

abbrev Coeff {J : Type} (m : J → Nat) (j : J) :=
  EuclideanSpace ℝ (Fin (m j))

abbrev ChannelMap {J : Type} (H : J → Type u) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)] (m : J → Nat) :=
  ∀ j, Coeff (J := J) m j →ₗ[ℝ] H j

def FeasibleSet {J : Type} (H : J → Type u) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)] (m : J → Nat)
    (Γ : ChannelMap (J := J) (H := H) m) (j : J) :
    Submodule ℝ (H j) :=
  LinearMap.range (Γ j)

instance feasibleSet_finiteDimensional {J : Type} (H : J → Type u)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    (m : J → Nat) (Γ : ChannelMap (H := H) m) (j : J) :
    FiniteDimensional ℝ (FeasibleSet (H := H) m Γ j) := by
  unfold FeasibleSet
  infer_instance

end

end SPT
