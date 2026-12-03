import P15.Core.Partial
import LadderCompose.Stochastic

open scoped BigOperators
namespace P15.FiniteLaw
open LadderCompose

abbrev Law (A B : Type) [Fintype B] := StochasticKernel A B

@[ext] theorem ext [Fintype B] (K L : Law A B) (h : ∀ a b,K a b=L a b) : K=L := by
  have hv : K.val=L.val := funext (fun a => funext (h a))
  cases K; cases L; cases hv; rfl

def identity [Fintype A] [DecidableEq A] : Law A A := StochasticKernel.identity

def comp [Fintype B] [Fintype C] (K : Law A B) (L : Law B C) : Law A C :=
  StochasticKernel.comp K L

@[simp] theorem left_unit [Fintype A] [Fintype B] [DecidableEq A] (K : Law A B) :
    comp identity K=K := by
  apply ext; intro a b
  exact congrFun (congrFun (identity_kernelComp K.val) a) b

@[simp] theorem right_unit [Fintype B] [DecidableEq B] (K : Law A B) :
    comp K identity=K := by
  apply ext; intro a b
  exact congrFun (congrFun (kernelComp_identity K.val) a) b

theorem assoc [Fintype B] [Fintype C] [Fintype D]
    (K : Law A B) (L : Law B C) (M : Law C D) :
    comp (comp K L) M=comp K (comp L M) := by
  apply ext; intro a d
  exact congrFun (congrFun (kernelComp_assoc K.val L.val M.val) a) d

/-- Selected maps embed by point masses, not by an unrecorded lift. -/
def point [Fintype B] [DecidableEq B] (f : A → B) : Law A B where
  val a b := if f a=b then 1 else 0
  nonnegative := by intros; split <;> norm_num
  row_mass_one := by intro a; simp [rowMass]

@[simp] theorem point_comp [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : B → C) : comp (point f) (point g)=point (g ∘ f) := by
  apply ext
  intro a c
  classical
  simp only [comp, StochasticKernel.comp, kernelComp, point, Function.comp_apply]
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    have hne : f a ≠ b := Ne.symm hb
    simp [hne]
  · simp

@[simp] theorem point_id [Fintype A] [DecidableEq A] : point (id : A → A)=identity := by
  apply ext; intro a b; simp [point,identity,StochasticKernel.identity,identityKernel,eq_comm]

theorem point_injective [Fintype B] [DecidableEq B] : Function.Injective (point : (A → B) → Law A B) := by
  intro f g h
  funext a
  have he := congrArg (fun K : Law A B => K a (f a)) h
  by_contra hn
  have hg : g a ≠ f a := Ne.symm hn
  simp [point,hg] at he

/-- Actual finite categorical structure; histories live above, not in its equality. -/
instance : CategoryTheory.Category Boundary where
  Hom a b := Law a.Carrier b.Carrier
  id a := identity
  comp f g := comp f g
  id_comp := by intros; apply left_unit
  comp_id := by intros; apply right_unit
  assoc := by intros; apply assoc

/-- Presentation-level cells contain possibly repeated atoms. -/
def atomMass [DecidableEq A] (xs : List (A × Rat)) (a : A) : Rat :=
  (xs.map (fun p => if p.1=a then p.2 else 0)).sum

def SameLaw [DecidableEq A] (xs ys : List (A × Rat)) : Prop :=
  ∀ a,atomMass xs a=atomMass ys a

theorem P15_T1_atom_permutation [DecidableEq A] (xs ys : List (A × Rat)) (h : xs.Perm ys) :
    SameLaw xs ys := by
  intro a
  exact (h.map (fun p => if p.1=a then p.2 else 0)).sum_eq

@[simp] theorem atomMass_append [DecidableEq A] (xs ys : List (A × Rat)) (a : A) :
    atomMass (xs++ys) a=atomMass xs a+atomMass ys a := by simp [atomMass]

theorem P15_T1_merge_duplicate [DecidableEq A] (a : A) (p q : Rat) :
    SameLaw [(a,p),(a,q)] [(a,p+q)] := by
  intro b; by_cases h:a=b <;> simp [atomMass,h]

/- Different atom lists are allowed to represent the same exact law. -/
end P15.FiniteLaw
