import P15.Core.Stopped
import SixBirds.Roles

/-! Source-role aliases are not assertions that all Six Birds primitives share
one intrinsic type. This is a concrete sorted partial algebraic presentation.
The wider semantic realization vocabulary in To Lay a Stone is recorded in docs.
No independence, exact-six minimality, or generative completeness is claimed. -/
namespace P15.Presentation
open LadderCompose P15.FiniteLaw
open scoped BigOperators

inductive Request : Type → Type → Type 1 where
 | descent {n m : Nat} : Request ((Fin n → Fin m) × Law (Fin n) (Fin n) × Law (Fin m) (Fin m)) Bool
 | factor {n m k : Nat} : Request ((Fin n → Fin m) × (Fin n → Fin k) × (Fin m → Fin k)) Bool
 | route {n m k : Nat} : Request (Law (Fin n) (Fin m) × Law (Fin m) (Fin k)) (Law (Fin n) (Fin k))
 | stage {n : Nat} (time : Nat) : Request (Law (Fin n) (Fin n)) (Law (Fin n) (Fin n))
 | package {n m : Nat} : Request (Law (Fin n) (Fin n) × Law (Fin n) (Fin m) × Law (Fin m) (Fin n)) (Law (Fin n) (Fin n))
 | audit {n : Nat} : Request ((Fin n → Rat) × (Fin n → Rat)) Rat

def role : Request A B → SixBirds.Role
 | .descent => .P1 | .factor => .P2 | .route => .P3
 | .stage _ => .P4 | .package => .P5 | .audit => .P6

def power {n} (K : Law (Fin n) (Fin n)) : Nat → Law (Fin n) (Fin n)
 | 0 => identity
 | t+1 => comp (power K t) K

def eval : Request A B → A → B
 | .descent, (q,K,L) => decide (∀ a b, (comp K (point q)) a b=(comp (point q) L) a b)
 | .factor, (q,r,d) => decide (∀ a,d (q a)=r a)
 | .route, (K,L) => comp K L
 | .stage t, K => power K t
 | .package, (K,Q,U) => comp (comp K Q) U
 | .audit, (p,q) => (∑ i, |p i-q i|)/2

/-- Typed generators have an explicit finite evaluator. Partial admission belongs
in the operation wrapper; it is not replaced by a permissive code label. -/
structure AdmittedGenerator (A B : Type) where
  program : Request A B
  domain : A → Bool

def invoke (g : AdmittedGenerator A B) (a : A) : Option B :=
  if g.domain a then some (eval g.program a) else none

theorem P15_T1_generator_defined (g : AdmittedGenerator A B) (a : A) :
    (∃ b,invoke g a=some b) ↔ g.domain a=true := by
  cases h:g.domain a <;> simp [invoke,h]

theorem P15_T1_descent_meaning {n m} (q : Fin n → Fin m)
    (K : Law (Fin n) (Fin n)) (L : Law (Fin m) (Fin m)) :
    eval .descent (q,K,L)=true ↔ comp K (point q)=comp (point q) L := by
  simp only [eval,decide_eq_true_eq]
  exact ⟨fun h => FiniteLaw.ext _ _ h,fun h a b => congrArg (fun M => M a b) h⟩

theorem P15_T1_factor_meaning {n m k} (q : Fin n → Fin m)
    (r : Fin n → Fin k) (d : Fin m → Fin k) :
    eval .factor (q,r,d)=true ↔ ∀ a,d (q a)=r a := by simp [eval]

theorem P15_T1_stage_add {n} (K : Law (Fin n) (Fin n)) (a b : Nat) :
    power K (a+b)=comp (power K a) (power K b) := by
  induction b with
  | zero => simp [power]
  | succ b ih => simpa [power,ih,FiniteLaw.assoc]

theorem P15_T1_package_interpretation {n m} (K : Law (Fin n) (Fin n))
    (Q : Law (Fin n) (Fin m)) (U : Law (Fin m) (Fin n)) :
    eval .package (K,Q,U)=comp K (comp Q U) := FiniteLaw.assoc _ _ _

theorem P15_T1_audit_nonnegative {n} (p q : Fin n → Rat) : 0≤eval .audit (p,q) := by
  exact div_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (by norm_num)

/-- The implemented packaging request admits only a supplied block reconstruction.
Its guard is a computed equation, not a trusted `valid` flag. -/
def blockGuard {n m} (p : Law (Fin n) (Fin n) × Law (Fin n) (Fin m) × Law (Fin m) (Fin n)) : Bool :=
  decide (∀ i j, (comp p.2.2 p.2.1) i j = (identity : Law (Fin m) (Fin m)) i j)

def blockGenerator (n m : Nat) : AdmittedGenerator
    (Law (Fin n) (Fin n) × Law (Fin n) (Fin m) × Law (Fin m) (Fin n))
    (Law (Fin n) (Fin n)) := ⟨.package,blockGuard⟩

theorem P15_T1_block_guard {n m} (K : Law (Fin n) (Fin n))
    (Q : Law (Fin n) (Fin m)) (U : Law (Fin m) (Fin n)) :
    blockGuard (K,Q,U)=true ↔ comp U Q=identity := by
  simp only [blockGuard,decide_eq_true_eq]
  exact ⟨fun h => FiniteLaw.ext _ _ h,fun h i j => congrArg (fun M => M i j) h⟩

end P15.Presentation
