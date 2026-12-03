import SixBirdsSAU.Framework.Certificate
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
Restriction of an original exact-update context to an operational support.
The lower profile, answer, lower return and declared claim/source registers are
retained. Mathematical witness pairs are retained explicitly. Descent and audit
require replay of the actual expression and primitive instrument policies.

The intersection construction supplies the least support containing declared
seeds and closed under the update and selected expression. This is operational
support generation, not a claim that every source theory package, intermediate
operation or native audit dependency has been generated.
-/

namespace SixBirdsSAU.Framework.SupportRestriction

variable {P : LowerProblemProfile} {p : P.Problem}
  (B : UpdateContext P p) (U : B.State → B.State)

def Closed (support : Set B.State) : Prop :=
  ∀ x ∈ support, U x ∈ support ∧ B.expression U x ∈ support

def generated (seeds : Set B.State) : Set B.State :=
  {x | ∀ support : Set B.State, seeds ⊆ support → Closed B U support → x ∈ support}

theorem seeds_le_generated (seeds : Set B.State) : seeds ⊆ generated B U seeds := by
  intro x member support contains _
  exact contains member

theorem generated_le (seeds support : Set B.State) (contains : seeds ⊆ support)
    (closed : Closed B U support) : generated B U seeds ⊆ support := by
  intro x member
  exact member support contains closed

theorem generated_closed (seeds : Set B.State) : Closed B U (generated B U seeds) := by
  intro x member
  constructor
  · intro support contains closed
    exact (closed x (member support contains closed)).1
  · intro support contains closed
    exact (closed x (member support contains closed)).2

/-- Actual witnesses, before any proposed support restriction. -/
structure Witnesses where
  strictPair : B.State × B.State
  strictSame : B.shadow strictPair.1 = B.shadow strictPair.2
  strictSplit : B.promotedView strictPair.1 ≠ B.promotedView strictPair.2
  updatePair : B.State × B.State
  updateSame : B.shadow updatePair.1 = B.shadow updatePair.2
  updateSplit : B.shadow (U updatePair.1) ≠ B.shadow (U updatePair.2)

theorem non_descent_has_pair (hidden : B.NonDesc U) :
    ∃ x y, B.shadow x = B.shadow y ∧ B.shadow (U x) ≠ B.shadow (U y) := by
  classical
  by_contra noPair
  exact hidden ((exact_update_descent_iff_no_split B.shadow U).mpr noPair)

/-- Original certificate truth supplies the pair data; no restricted conclusion
or previously populated restricted certificate is an input. -/
noncomputable def witnessesOfCertificate {a : Ans0 P p} (W : ProofPackage B U a) :
    Witnesses B U := by
  classical
  exact Classical.choice (by
    obtain ⟨x, y, same, split⟩ := W.strictness
    obtain ⟨s, t, oldSame, updateSplit⟩ := non_descent_has_pair B U W.nonDescent
    exact ⟨⟨(x, y), same, split, (s, t), oldSame, updateSplit⟩⟩)

def Witnesses.seeds (w : Witnesses B U) (lowerSeeds : Set B.State) : Set B.State :=
  lowerSeeds ∪ {w.strictPair.1, w.strictPair.2, w.updatePair.1, w.updatePair.2}

def Retained (w : Witnesses B U) (support : Set B.State) : Prop :=
  w.strictPair.1 ∈ support ∧ w.strictPair.2 ∈ support ∧
    w.updatePair.1 ∈ support ∧ w.updatePair.2 ∈ support

theorem generated_retains (w : Witnesses B U) (lowerSeeds : Set B.State) :
    Retained B U w (generated B U (w.seeds B U lowerSeeds)) := by
  have contains := seeds_le_generated B U (w.seeds B U lowerSeeds)
  refine ⟨contains ?_, contains ?_, contains ?_, contains ?_⟩ <;>
    simp [Witnesses.seeds, Set.mem_insert_iff]

theorem generated_contains_lower (w : Witnesses B U) (lowerSeeds : Set B.State) :
    lowerSeeds ⊆ generated B U (w.seeds B U lowerSeeds) := by
  intro x member
  exact seeds_le_generated B U _ (Or.inl member)

variable {B U}

/-- Extend an operation by the identity outside its declared support. -/
noncomputable def lift (support : Set B.State) (V : support → support) :
    B.State → B.State := by
  classical
  exact fun x => if h : x ∈ support then (V ⟨x, h⟩).val else x

theorem lift_on_support (support : Set B.State) (V : support → support) (x : support) :
    lift support V x.val = (V x).val := by
  classical
  simp [lift, x.property]

theorem lift_off_support (support : Set B.State) (V : support → support)
    (x : B.State) (outside : x ∉ support) : lift support V x = x := by
  classical
  simp [lift, outside]

def update (support : Set B.State) (closed : ∀ x ∈ support, U x ∈ support) :
    support → support := fun x => ⟨U x.val, closed x.val x.property⟩

def ExpressionSafe (support : Set B.State) (V : support → support) : Prop :=
  ∀ x : support, B.expression (lift support V) x.val ∈ support

/-- Arbitrary restricted operations have a total expression; the identity
fallback cannot be used at the selected operation once replay and closure hold. -/
noncomputable def context (support : Set B.State) : UpdateContext P p := by
  classical
  exact {
    State := support
    Lower := B.Lower
    PromotedView := B.PromotedView
    Claim := B.Claim
    Source := B.Source
    shadow := fun x => B.shadow x.val
    promotedView := fun x => B.promotedView x.val
    expression := fun V x =>
      if h : B.expression (lift support V) x.val ∈ support
      then ⟨B.expression (lift support V) x.val, h⟩ else x
    lowerReturn := B.lowerReturn
    available := B.available
    permitted := B.permitted
    claimed := fun V a => B.claimed (lift support V) a
    declaredSources := B.declaredSources
    usedSources := fun V a => B.usedSources (lift support V) a
    admissible := fun V => B.admissible (lift support V) ∧ ExpressionSafe (B := B) support V
    gate := fun V a => B.gate (lift support V) a }

def ExpressionReplay (support : Set B.State)
    (closed : ∀ x ∈ support, U x ∈ support) : Prop :=
  ∀ x : support, B.expression (lift support (update support closed)) x.val =
    B.expression U x.val

/-- Component equations retain the original instrument; these are not a
restricted AuditPasses or usefulness conclusion supplied as a record field. -/
structure PolicyReplay (support : Set B.State)
    (closed : ∀ x ∈ support, U x ∈ support) (a : Ans0 P p) : Prop where
  admissible : B.admissible (lift support (update support closed)) ↔ B.admissible U
  gate : B.gate (lift support (update support closed)) a = B.gate U a
  claims : ∀ c, B.claimed (lift support (update support closed)) a c ↔ B.claimed U a c
  sources : ∀ s,
    B.usedSources (lift support (update support closed)) a s ↔ B.usedSources U a s

theorem selected_expression_safe (support : Set B.State) (closed : Closed B U support)
    (replay : ExpressionReplay (B := B) (U := U) support (fun x h => (closed x h).1)) :
    ExpressionSafe (B := B) support (update support (fun x h => (closed x h).1)) := by
  intro x
  rw [replay x]
  exact (closed x.val x.property).2

/-- No accepted operation can use the adapter's fallback, including operations
other than the originally selected one. -/
theorem admissible_expression_preserved (support : Set B.State) (V : support → support)
    (admissible : (context (B := B) support).admissible V) (x : support) :
    ((context (B := B) support).expression V x).val = B.expression (lift support V) x.val := by
  classical
  have safe := admissible.2 x
  simp only [context, dif_pos safe]

theorem unsafe_expression_blocks (support : Set B.State) (V : support → support)
    (escapes : ¬ ExpressionSafe (B := B) support V) (a : Ans0 P p) :
    ¬ SAU (context (B := B) support) V a := by
  rintro ⟨W⟩
  exact escapes W.audit.1.2

theorem expression_preserved (support : Set B.State) (closed : Closed B U support)
    (replay : ExpressionReplay (B := B) (U := U) support (fun x h => (closed x h).1))
    (x : support) :
    ((context (B := B) support).expression
      (update support (fun x h => (closed x h).1)) x).val = B.expression U x.val := by
  classical
  have member : B.expression (lift support
      (update support (fun x h => (closed x h).1))) x.val ∈ support := by
    rw [replay x]
    exact (closed x.val x.property).2
  simp only [context, dif_pos member]
  exact replay x

theorem strictness_retained (support : Set B.State) (w : Witnesses B U)
    (retained : Retained B U w support) :
    Strict (context (B := B) support).shadow (context (B := B) support).promotedView :=
  ⟨⟨w.strictPair.1, retained.1⟩, ⟨w.strictPair.2, retained.2.1⟩,
    w.strictSame, w.strictSplit⟩

theorem non_descent_retained (support : Set B.State)
    (closed : ∀ x ∈ support, U x ∈ support) (w : Witnesses B U)
    (retained : Retained B U w support) :
    (context (B := B) support).NonDesc (update support closed) := by
  rintro ⟨lower, descended⟩
  have left := descended ⟨w.updatePair.1, retained.2.2.1⟩
  have right := descended ⟨w.updatePair.2, retained.2.2.2⟩
  apply w.updateSplit
  exact left.trans ((congrArg lower w.updateSame).trans right.symm)

theorem descent_retained (support : Set B.State) (closed : Closed B U support)
    (replay : ExpressionReplay (B := B) (U := U) support (fun x h => (closed x h).1))
    (a : Ans0 P p) (descended : B.Desc U a) :
    (context (B := B) support).Desc (update support (fun x h => (closed x h).1)) a := by
  intro x
  change B.shadow (((context (B := B) support).expression
    (update support (fun x h => (closed x h).1)) x).val) = B.lowerReturn a (B.shadow x.val)
  rw [expression_preserved support closed replay x]
  exact descended x.val

theorem audit_retained_iff (support : Set B.State)
    (closed : ∀ x ∈ support, U x ∈ support) (a : Ans0 P p)
    (safe : ExpressionSafe (B := B) support (update support closed))
    (replay : PolicyReplay (B := B) (U := U) support closed a) :
    (context (B := B) support).AuditPasses (update support closed) a ↔ B.AuditPasses U a := by
  have claims : B.claimed (lift support (update support closed)) a = B.claimed U a :=
    funext (fun c => propext (replay.claims c))
  have sources : B.usedSources (lift support (update support closed)) a = B.usedSources U a :=
    funext (fun s => propext (replay.sources s))
  simp only [UpdateContext.AuditPasses, context, replay.admissible, replay.gate,
    claims, sources, safe, and_true]

/-- All six fields concern the original P, p and answer, with explicit return and
policy replay. Pair retention and operational closure are mathematical inputs. -/
def restrictCertificate (support : Set B.State) (closed : Closed B U support)
    (w : Witnesses B U) (retained : Retained B U w support)
    (expressionReplay : ExpressionReplay (B := B) (U := U) support (fun x h => (closed x h).1))
    {a : Ans0 P p}
    (policyReplay : PolicyReplay (B := B) (U := U) support (fun x h => (closed x h).1) a)
    (W : ProofPackage B U a) :
    ProofPackage (context (B := B) support) (update support (fun x h => (closed x h).1)) a := by
  have audit := (audit_retained_iff support _ a
    (selected_expression_safe support closed expressionReplay) policyReplay).mpr W.audit
  exact ⟨W.saturation, strictness_retained support w retained,
    non_descent_retained support _ w retained,
    ⟨descent_retained support closed expressionReplay a W.auditedDescent.1, W.resolution, audit⟩,
    W.resolution, audit⟩

/-- The actual inclusion commutes with both selected operations. -/
theorem inclusion_preserves_operations (support : Set B.State) (closed : Closed B U support)
    (replay : ExpressionReplay (B := B) (U := U) support (fun x h => (closed x h).1))
    (x : support) :
    (update support (fun x h => (closed x h).1) x).val = U x.val ∧
    ((context (B := B) support).expression
      (update support (fun x h => (closed x h).1)) x).val = B.expression U x.val :=
  ⟨rfl, expression_preserved support closed replay x⟩

/-- Construct the support and all six restricted fields from the original
certificate and primitive replay laws, rather than an assumed core certificate. -/
def generatedCertificate {a : Ans0 P p} (W : ProofPackage B U a)
    (w : Witnesses B U) (lowerSeeds : Set B.State)
    (expressionReplay : ExpressionReplay (B := B) (U := U)
      (generated B U (w.seeds B U lowerSeeds))
      (fun x h => (generated_closed B U (w.seeds B U lowerSeeds) x h).1))
    (policyReplay : PolicyReplay (B := B) (U := U)
      (generated B U (w.seeds B U lowerSeeds))
      (fun x h => (generated_closed B U (w.seeds B U lowerSeeds) x h).1) a) :
    ProofPackage (context (B := B) (generated B U (w.seeds B U lowerSeeds)))
      (update (generated B U (w.seeds B U lowerSeeds))
        (fun x h => (generated_closed B U (w.seeds B U lowerSeeds) x h).1)) a :=
  restrictCertificate _ (generated_closed B U _) w (generated_retains B U w lowerSeeds)
    expressionReplay policyReplay W

theorem lift_full_update (closed : ∀ x ∈ (Set.univ : Set B.State), U x ∈ Set.univ) :
    lift Set.univ (update Set.univ closed) = U := by
  classical
  funext x
  simp [lift, update]

/-- With full support, every original certificate returns without additional
replay hypotheses. The same arbitrary profile, answer and policies are retained. -/
noncomputable def fullSupportCertificate {a : Ans0 P p} (W : ProofPackage B U a) :
    ProofPackage (context (B := B) Set.univ)
      (update (U := U) Set.univ (fun x _ => Set.mem_univ (U x))) a := by
  let w := witnessesOfCertificate B U W
  have closed : Closed B U Set.univ :=
    fun x _ => ⟨Set.mem_univ (U x), Set.mem_univ (B.expression U x)⟩
  have retained : Retained B U w Set.univ := ⟨trivial, trivial, trivial, trivial⟩
  have expressionReplay : ExpressionReplay (B := B) (U := U) Set.univ
      (fun x h => (closed x h).1) := by
    intro x
    rw [lift_full_update]
  have policyReplay : PolicyReplay (B := B) (U := U) Set.univ
      (fun x h => (closed x h).1) a := by
    constructor
    · rw [lift_full_update]
    · rw [lift_full_update]
    · intro c
      rw [lift_full_update]
    · intro s
      rw [lift_full_update]
  exact restrictCertificate Set.univ closed w retained expressionReplay policyReplay W

theorem original_registers_retained (support : Set B.State) :
    (context (B := B) support).lowerReturn = B.lowerReturn ∧
    (context (B := B) support).available = B.available ∧
    (context (B := B) support).permitted = B.permitted ∧
    (context (B := B) support).declaredSources = B.declaredSources :=
  ⟨rfl, rfl, rfl, rfl⟩

end SixBirdsSAU.Framework.SupportRestriction
