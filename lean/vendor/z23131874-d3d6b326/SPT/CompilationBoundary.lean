import SPT.FiniteKernel
import SPT.PackagingEquiv

namespace SPT

universe u v w
variable {Z : Type u} {X : Type v} {A : Type w}

/-- Equality of complete output distributions from two point inputs. -/
def SameRow (M : Matrix Z X ℝ) (i j : Z) : Prop := ∀ x, M i x = M j x

theorem sameRow_lensMatrix_iff [DecidableEq X] (f : Z → X) (i j : Z) :
    SameRow (lensMatrix f) i j ↔ f i = f j := by
  constructor
  · intro h
    have hx := h (f i)
    by_contra hne
    simp [lensMatrix, Ne.symm hne] at hx
  · intro h x
    simp [lensMatrix, h]

theorem sameRow_mul {Y : Type*} [Fintype X]
    {M : Matrix Z X ℝ} (N : Matrix X Y ℝ) {i j : Z}
    (h : SameRow M i j) : SameRow (M * N) i j := by
  intro y
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [h x]

/-- Once a one-step kernel has identified two input laws, no later power can
    recover that distinction. This uses no positivity or mixing assumptions. -/
theorem sameRow_positive_power [Fintype Z] [DecidableEq Z]
    {P : Matrix Z Z ℝ} {i j : Z} (h : SameRow P i j) (τ : ℕ) :
    SameRow (P ^ (τ + 1)) i j := by
  rw [pow_succ']
  exact sameRow_mul (P ^ τ) h

/-- An actual empirical operator inherits the information loss of evolution,
    for every lens and every prototype matrix. -/
theorem sameRow_empirical [Fintype Z] [Fintype X] [DecidableEq Z]
    {P : Matrix Z Z ℝ} {i j : Z} (h : SameRow P i j)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    SameRow (P ^ (τ + 1) * Q * U) i j :=
  sameRow_mul U (sameRow_mul Q (sameRow_positive_power h τ))

/-- A faithful source step on an encoded point state. Hidden coordinates are
    allowed; the commuting point-state semantics must still be respected. -/
def EncodesDeterministicStep [DecidableEq Z]
    (c : A → Z) (F : A → A) (P : Matrix Z Z ℝ) : Prop :=
  ∀ a z, P (c a) z = if c (F a) = z then 1 else 0

/-- Source package equality is reflected as well as preserved. Without
    reflection even a constant map would be a vacuous "simulation". -/
def ReflectsPackaging (c : A → Z) (e : A → A) (E : Matrix Z Z ℝ) : Prop :=
  ∀ a b, SameRow E (c a) (c b) ↔ PackEq e a b

theorem encoded_collision_sameRow [DecidableEq Z]
    {c : A → Z} {F : A → A} {P : Matrix Z Z ℝ}
    (hstep : EncodesDeterministicStep c F P) {a b : A} (hab : F a = F b) :
    SameRow P (c a) (c b) := by
  intro z
  rw [hstep a z, hstep b z, hab]

/-- The no-go theorem quantifies over every finite target extension, lens,
    prototype matrix, and positive horizon. Its source step/reflection premises
    define the simulation notion; it does not prohibit other notions by fiat. -/
theorem no_faithful_compilation_after_collision
    [Fintype Z] [Fintype X] [DecidableEq Z]
    {c : A → Z} {F e : A → A} {P : Matrix Z Z ℝ}
    (hstep : EncodesDeterministicStep c F P)
    {a b : A} (hab : F a = F b) (hne : ¬ PackEq e a b)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ ReflectsPackaging c e (P ^ (τ + 1) * Q * U) := by
  intro hreflect
  exact hne ((hreflect a b).mp
    (sameRow_empirical (encoded_collision_sameRow hstep hab) Q U τ))

/-- The missing condition is derived from a valid compiler, not assumed away:
    source packaging must descend through the source update's fibers. -/
theorem faithful_compilation_requires_source_descent
    [Fintype Z] [Fintype X] [DecidableEq Z]
    {c : A → Z} {F e : A → A} {P : Matrix Z Z ℝ}
    (hstep : EncodesDeterministicStep c F P)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ)
    (hreflect : ReflectsPackaging c e (P ^ (τ + 1) * Q * U))
    (a b : A) (hab : F a = F b) : PackEq e a b :=
  (hreflect a b).mp (sameRow_empirical (encoded_collision_sameRow hstep hab) Q U τ)

/-- An inhabited, finite, autonomous stochastic source for the obstruction. -/
theorem bool_collapse_source_stochastic :
    Stochastic (lensMatrix (fun _ : Bool => false)) := lensMatrix_stochastic _

/-- The two-state counterexample rules out every finite state extension under
    the declared faithful step and reflected-package semantics. -/
theorem no_faithful_compilation_for_bool_collapse
    [Fintype Z] [Fintype X] [DecidableEq Z]
    {c : Bool → Z} {P : Matrix Z Z ℝ}
    (hstep : EncodesDeterministicStep c (fun _ => false) P)
    (Q : Matrix Z X ℝ) (U : Matrix X Z ℝ) (τ : ℕ) :
    ¬ ReflectsPackaging c id (P ^ (τ + 1) * Q * U) := by
  apply no_faithful_compilation_after_collision hstep (a := false) (b := true) rfl
  simp [PackEq]

end SPT
