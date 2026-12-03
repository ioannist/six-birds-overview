import LessMore.Dynamics.Autonomy

/-!
# LessMore.Toys.AutonomyByForgetting

The exact four-state minimum witness for LDML-T8.
-/

namespace LessMore.Toys.AutonomyByForgetting

open LessMore
open LessMore.Dynamics

inductive Point4 where
  | a | b | c | d
  deriving DecidableEq

inductive Fine3 where
  | ab | c | d
  deriving DecidableEq

inductive Coarse2 where
  | ab | cd
  deriving DecidableEq

/-- Two disjoint two-cycles: `a↔c` and `b↔d`. -/
def F : Point4 → Point4
  | .a => .c
  | .b => .d
  | .c => .a
  | .d => .b

/-- The failing three-block interface `{a,b}|{c}|{d}`. -/
def fine : Point4 → Fine3
  | .a | .b => .ab
  | .c => .c
  | .d => .d

/-- The least stable coarsening `{a,b}|{c,d}`. -/
def coarse : Point4 → Coarse2
  | .a | .b => .ab
  | .c | .d => .cd

/-- Exact nonconstant macro-law: the two classes swap. -/
def macroSwap : Coarse2 → Coarse2
  | .ab => .cd
  | .cd => .ab

/-- The coarse interface factors through the fine one. -/
theorem fine_to_coarse : Coarsens fine coarse := by
  apply kernelRefines_implies_coarsens
  intro x y h
  cases x <;> cases y <;> simp [fine, coarse] at h ⊢

/-- The pair `a,b` is a split-pair obstruction at the fine interface. -/
theorem fine_split : HasSplitPair fine F fine := by
  refine ⟨Point4.a, Point4.b, rfl, ?_⟩
  decide

/-- The microdynamics does not descend through the fine interface. -/
theorem fine_not_lawful : ¬ LawDescends fine F fine :=
  not_lawDescends_of_hasSplitPair fine F fine fine_split

/-- The swap law commutes with the coarse lens. -/
theorem macroSwap_commutes (x : Point4) :
    macroSwap (coarse x) = coarse (F x) := by
  cases x <;> rfl

/-- The coarser interface carries the exact swap law. -/
theorem coarse_lawful : LawDescends coarse F coarse := by
  refine ⟨fun y => macroSwap y.val, ?_⟩
  intro x
  exact macroSwap_commutes x

/-- The descended law is nonconstant. -/
theorem coarse_macro_nonconstant : MacroNonconstant F coarse := by
  refine ⟨Point4.a, Point4.c, ?_⟩
  decide

/-- The coarser interface genuinely merges the two singleton fine classes. -/
theorem genuine_merge :
    coarse Point4.c = coarse Point4.d ∧ fine Point4.c ≠ fine Point4.d := by
  exact ⟨rfl, by decide⟩

/-- LDML-T8 certificate. -/
theorem autonomy_by_forgetting : AutonomyByForgetting F fine coarse := by
  exact autonomy_of_genuine_merge F fine coarse
    fine_to_coarse fine_not_lawful coarse_lawful coarse_macro_nonconstant
    Point4.c Point4.d genuine_merge.1 genuine_merge.2

/-- Kernel relation of the fine interface. -/
def theta (x y : Point4) : Prop := fine x = fine y

/-- The initial identification `a~b` forces the new identification `c~d` after
one forward closure step. -/
theorem stable_closure_merges_cd :
    StableClosureRel F theta Point4.c Point4.d := by
  exact StableClosureRel.step (x := Point4.a) (y := Point4.b)
    (StableClosureRel.base (rfl : theta Point4.a Point4.b))

/-- The coarse kernel is an equivalence relation. -/
theorem coarseKernel_equivalence :
    Equivalence (fun x y : Point4 => coarse x = coarse y) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The coarse kernel contains the fine kernel. -/
theorem fineKernel_in_coarseKernel :
    RelContains theta (fun x y : Point4 => coarse x = coarse y) := by
  intro x y h
  cases x <;> cases y <;> simp [theta, fine, coarse] at h ⊢

/-- The coarse kernel is stable under `F`. -/
theorem coarseKernel_stable :
    FStable F (fun x y : Point4 => coarse x = coarse y) := by
  intro x y h
  calc
    coarse (F x) = macroSwap (coarse x) := (macroSwap_commutes x).symm
    _ = macroSwap (coarse y) := by rw [h]
    _ = coarse (F y) := macroSwap_commutes y

/-- Universal minimality places every generated identification inside the
coarse kernel. -/
theorem stable_closure_bounded_by_coarse :
    RelContains (StableClosureRel F theta)
      (fun x y : Point4 => coarse x = coarse y) := by
  exact stableClosure_minimal F theta
    (fun x y : Point4 => coarse x = coarse y)
    coarseKernel_equivalence fineKernel_in_coarseKernel coarseKernel_stable

/-- The stable closure is nonterminal: it does not merge the two macroclasses. -/
theorem stable_closure_not_terminal :
    ¬ StableClosureRel F theta Point4.a Point4.c := by
  intro h
  have hcoarse := stable_closure_bounded_by_coarse h
  cases hcoarse

/-- The witness exposes both same-class generators and one cross-class
separation, enough to identify the declared two-class stable quotient. -/
theorem stable_closure_shape :
    StableClosureRel F theta Point4.a Point4.b ∧
      StableClosureRel F theta Point4.c Point4.d ∧
      ¬ StableClosureRel F theta Point4.a Point4.c := by
  exact ⟨StableClosureRel.base rfl,
    stable_closure_merges_cd,
    stable_closure_not_terminal⟩

end LessMore.Toys.AutonomyByForgetting
