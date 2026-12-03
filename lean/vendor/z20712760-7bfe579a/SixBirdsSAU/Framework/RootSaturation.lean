import SixBirdsSAU.Framework.RootProfile

/-!
Constructive root/composite reflection from the original candidate test.
A finite composition of one update is lowered explicitly. No non-descent
certificate, essentiality predicate or audit-indifference law is an input to
the mathematical necessity derivation. The candidate/equation binding and
selected constructor are explicit applicability conditions, not consequences
of acceptance for arbitrary trace profiles.
-/
namespace SixBirdsSAU.Framework.RootSaturation

inductive Expression where
  | identity
  | source
  | compose (first second : Expression)
  deriving DecidableEq, Repr

def Expression.degree : Expression → Nat
  | .identity => 0
  | .source => 1
  | .compose first second => first.degree + second.degree

def Expression.evaluate {X : Type u} (operation : X → X) : Expression → X → X
  | .identity => id
  | .source => operation
  | .compose first second => first.evaluate operation ∘ second.evaluate operation

theorem Expression.evaluate_power {X : Type u} (expression : Expression) (operation : X → X) :
    expression.evaluate operation = operation^[expression.degree] := by
  induction expression with
  | identity => rfl
  | source => exact (Function.iterate_one _).symm
  | compose first second firstLaw secondLaw =>
    rw [Expression.evaluate, firstLaw, secondLaw, Expression.degree, Function.iterate_add]

theorem Expression.evaluate_identity {X : Type u} (expression : Expression) :
    expression.evaluate (id : X → X) = id := by
  rw [expression.evaluate_power, Function.iterate_id]

theorem Expression.lowering {X : Type u} {Y : Type v} (expression : Expression)
    (projection : X → Y) (operation : X → X) (lower : Y → Y)
    (commutes : ∀ state, projection (operation state) = lower (projection state)) :
    ∀ state, projection (expression.evaluate operation state) =
      expression.evaluate lower (projection state) := by
  rw [expression.evaluate_power, expression.evaluate_power]
  exact RootProfile.iterate_descends projection operation lower commutes expression.degree

variable {P : LowerProblemProfile} {p : P.Problem}

/-- Every lower endomap maps to an actual candidate with this exact equation.
Restricted or linear-only candidate classes require a separate closure and
equation argument. Negative answers may also satisfy this binding; the selected
pure-source expression remains an independent hypothesis. -/
structure EndomapBinding (context : UpdateContext P p) where
  arity : Nat
  target : context.Lower → context.Lower
  candidate : (context.Lower → context.Lower) → Cand0 P p
  candidateEquation : ∀ lower,
    CandidatePasses P p (candidate lower) ↔ lower^[arity] = target
  answerEquation : ∀ answer, AnswerPasses P p answer → context.lowerReturn answer = target

variable {context : UpdateContext P p} (binding : EndomapBinding context)

/-- A descending source yields the actual lower candidate obtained by its
indicated iterate. This constructs the candidate rather than postulating a
recovery map from an already accepted returned answer. -/
theorem candidate_from_descending_composite (expression : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : expression.degree = binding.arity * multiplicity)
    (selected : context.expression operation = expression.evaluate operation)
    (onto : Function.Surjective context.shadow)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer)
    (lower : context.Lower → context.Lower)
    (commutes : ∀ state, context.shadow (operation state) = lower (context.shadow state)) :
    CandidatePasses P p (binding.candidate (lower^[multiplicity])) := by
  apply (binding.candidateEquation _).mpr
  funext y
  obtain ⟨state, rfl⟩ := onto y
  have equation := returned state
  change context.shadow (context.expression operation state) = context.lowerReturn answer (context.shadow state) at equation
  rw [selected, expression.lowering context.shadow operation lower commutes,
    expression.evaluate_power, degree, Nat.mul_comm binding.arity multiplicity,
    Function.iterate_mul, binding.answerEquation answer passes] at equation
  exact equation

theorem saturation_forces_non_descent (expression : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : expression.degree = binding.arity * multiplicity)
    (selected : context.expression operation = expression.evaluate operation)
    (onto : Function.Surjective context.shadow)
    (saturated : ProfileSaturated P p)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer) :
    context.NonDesc operation := by
  rintro ⟨lower, commutes⟩
  exact saturated _ (candidate_from_descending_composite binding expression multiplicity
    operation answer degree selected onto returned passes lower commutes)

include binding in
/-- A zero-source composite returns an already lower identity. Under the
binding it would make identity a passing original candidate. Saturation
excludes degree zero; the exponent bound then additionally uses the declared
arity bound and degree divisibility. -/
theorem saturation_excludes_zero_degree (expression : Expression)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (selected : context.expression operation = expression.evaluate operation)
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer) :
    expression.degree ≠ 0 := by
  intro zero
  apply saturated (binding.candidate id)
  apply (binding.candidateEquation id).mpr
  rw [Function.iterate_id]
  funext y
  obtain ⟨state, rfl⟩ := onto y
  have equation := returned state
  change context.shadow (context.expression operation state) = context.lowerReturn answer (context.shadow state) at equation
  rw [selected, expression.evaluate_power, zero, Function.iterate_zero,
    binding.answerEquation answer passes] at equation
  exact equation

theorem saturation_forces_exponent_bound (expression : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (arity : 2 ≤ binding.arity) (degree : expression.degree = binding.arity * multiplicity)
    (selected : context.expression operation = expression.evaluate operation)
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer) :
    2 ≤ expression.degree := by
  have nonzero := saturation_excludes_zero_degree binding expression operation answer
    selected onto saturated returned passes
  have positive : 1 ≤ multiplicity := by
    by_contra absent
    have zero : multiplicity = 0 := by omega
    exact nonzero (by rw [degree, zero, Nat.mul_zero])
  rw [degree]
  calc
    2 = 2 * 1 := by decide
    _ ≤ 2 * multiplicity := Nat.mul_le_mul_left 2 positive
    _ ≤ binding.arity * multiplicity := Nat.mul_le_mul_right multiplicity arity

/-- A promoted interface that retains the actual update's lower effect
separates the split pair forced by mathematical non-descent. -/
theorem non_descent_forces_retained_strictness (operation : context.State → context.State)
    (hidden : context.NonDesc operation)
    (retains : ∀ first second, context.promotedView first = context.promotedView second →
      context.shadow (operation first) = context.shadow (operation second)) :
    Strict context.shadow context.promotedView := by
  have split : ∃ first second, context.shadow first = context.shadow second ∧
      context.shadow (operation first) ≠ context.shadow (operation second) := by
    by_contra absent
    exact hidden ((exact_update_descent_iff_no_split context.shadow operation).mpr absent)
  obtain ⟨first, second, same, different⟩ := split
  exact ⟨first, second, same, fun views => different (retains first second views)⟩

theorem root_profile_from_saturation (expression : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (arity : 2 ≤ binding.arity) (degree : expression.degree = binding.arity * multiplicity)
    (selected : context.expression operation = expression.evaluate operation)
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.AuditedReturn operation answer) :
    RootProfile.At context operation answer expression.degree := by
  have passes := returned.2.1.2.1
  exact ⟨saturation_forces_exponent_bound binding expression multiplicity operation answer
      arity degree selected onto saturated returned.1 passes,
    saturation_forces_non_descent binding expression multiplicity operation answer
      degree selected onto saturated returned.1 passes,
    selected.trans (expression.evaluate_power operation), returned⟩

/-- Saturation, the mathematical return and an update-retaining view derive
the non-descent and strictness fields. Original acceptance and audit policies
remain necessary for the other fields and are not replaced by this theorem. -/
def certificate_from_saturation (expression : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (arity : 2 ≤ binding.arity) (degree : expression.degree = binding.arity * multiplicity)
    (selected : context.expression operation = expression.evaluate operation)
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.AuditedReturn operation answer)
    (retains : ∀ first second, context.promotedView first = context.promotedView second →
      context.shadow (operation first) = context.shadow (operation second)) :
    ProofPackage context operation answer :=
  let profile := root_profile_from_saturation binding expression multiplicity operation answer
    arity degree selected onto saturated returned
  RootProfile.certificate profile saturated
    (non_descent_forces_retained_strictness operation profile.2.1 retains)

end SixBirdsSAU.Framework.RootSaturation
