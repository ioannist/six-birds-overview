import SixBirdsSAU.Framework.RootSaturation

/-!
Mathematical support extraction for a checked root/composite head. A finite
word may use several declared updates, including updates already represented
below. Descent of every used update constructs descent of the actual word;
the original candidate equation then contradicts saturation. Thus some used
update fails descent. The trace adapter is separate and requires explicit reader and ancestry laws. Occurrence in a word does not assert audit essentiality, and the
extracted leaf does not inherit the head's full certificate automatically.
-/
namespace SixBirdsSAU.Framework.RootSupport
open RootSaturation

inductive Word (Source : Type u) where
  | identity
  | source (name : Source)
  | compose (first second : Word Source)

def Word.support {Source : Type u} : Word Source → List Source
  | .identity => []
  | .source name => [name]
  | .compose first second => first.support ++ second.support

def Word.evaluate {Source : Type u} {State : Type v}
    (operations : Source → State → State) : Word Source → State → State
  | .identity => id
  | .source name => operations name
  | .compose first second => first.evaluate operations ∘ second.evaluate operations

/-- Composition lowers actual used primitives; unused registry entries
need no representative. Each lower map is constructed from supplied maps. -/
theorem Word.descends_of_sources {Source : Type u} {State : Type v} {Lower : Type w}
    (word : Word Source) (shadow : State → Lower) (operations : Source → State → State)
    (sources : ∀ name ∈ word.support, ExactUpdateDescends shadow (operations name)) :
    ExactUpdateDescends shadow (word.evaluate operations) := by
  induction word with
  | identity => exact ⟨id, fun _ => rfl⟩
  | source name => exact sources name (by simp [Word.support])
  | compose first second firstLaw secondLaw =>
    obtain ⟨lowerFirst, firstDiagram⟩ := firstLaw
      (fun name member => sources name (by simp [Word.support, member]))
    obtain ⟨lowerSecond, secondDiagram⟩ := secondLaw
      (fun name member => sources name (by simp [Word.support, member]))
    exact ⟨lowerFirst ∘ lowerSecond, fun state =>
      (firstDiagram _).trans (congrArg lowerFirst (secondDiagram state))⟩

theorem Word.non_descending_source {Source : Type u} {State : Type v} {Lower : Type w}
    (word : Word Source) (shadow : State → Lower) (operations : Source → State → State)
    (hidden : ¬ ExactUpdateDescends shadow (word.evaluate operations)) :
    ∃ name ∈ word.support, ¬ ExactUpdateDescends shadow (operations name) := by
  classical
  by_contra absent
  apply hidden
  apply word.descends_of_sources shadow operations
  intro name member
  by_contra lacks
  exact absent ⟨name, member, lacks⟩

variable {P : LowerProblemProfile} {p : P.Problem} {context : UpdateContext P p}

/-- The root head is tied to the original selected return, while its body
may be a word rather than the named operation of that context. The actual
candidate is the indicated iterate of the body's lower representative. -/
theorem candidate_from_lowered_word {Source : Type u} (binding : EndomapBinding context)
    (word : Word Source) (operations : Source → context.State → context.State)
    (head : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : head.degree = binding.arity * multiplicity)
    (selected : context.expression operation = head.evaluate (word.evaluate operations))
    (onto : Function.Surjective context.shadow)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer)
    (lower : context.Lower → context.Lower)
    (commutes : ∀ state, context.shadow (word.evaluate operations state) = lower (context.shadow state)) :
    CandidatePasses P p (binding.candidate (lower^[multiplicity])) := by
  apply (binding.candidateEquation _).mpr
  funext y
  obtain ⟨state, rfl⟩ := onto y
  have equation := returned state
  change context.shadow (context.expression operation state) =
    context.lowerReturn answer (context.shadow state) at equation
  rw [selected, head.lowering context.shadow (word.evaluate operations) lower commutes,
    head.evaluate_power, degree, Nat.mul_comm binding.arity multiplicity,
    Function.iterate_mul, binding.answerEquation answer passes] at equation
  exact equation

theorem root_word_non_descent {Source : Type u} (binding : EndomapBinding context)
    (word : Word Source) (operations : Source → context.State → context.State)
    (head : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : head.degree = binding.arity * multiplicity)
    (selected : context.expression operation = head.evaluate (word.evaluate operations))
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer) :
    ¬ ExactUpdateDescends context.shadow (word.evaluate operations) := by
  rintro ⟨lower, commutes⟩
  exact saturated _ (candidate_from_lowered_word binding word operations head multiplicity
    operation answer degree selected onto returned passes lower commutes)

theorem root_support_non_descent {Source : Type u} (binding : EndomapBinding context)
    (word : Word Source) (operations : Source → context.State → context.State)
    (head : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : head.degree = binding.arity * multiplicity)
    (selected : context.expression operation = head.evaluate (word.evaluate operations))
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer) :
    ∃ name ∈ word.support, ¬ ExactUpdateDescends context.shadow (operations name) :=
  word.non_descending_source context.shadow operations
    (root_word_non_descent binding word operations head multiplicity operation answer
      degree selected onto saturated returned passes)

/-- Any replacement within this same root-head grammar whose used sources
all descend fails the mathematical return or numerical answer test. This
does not exclude replacements using a different head or an accepted input
outside that grammar, and it asserts no node-specific essentiality. -/
theorem descending_root_replacement_blocked {Source : Type u}
    (binding : EndomapBinding context) (word : Word Source)
    (operations : Source → context.State → context.State) (head : Expression)
    (multiplicity : Nat) (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : head.degree = binding.arity * multiplicity)
    (selected : context.expression operation = head.evaluate (word.evaluate operations))
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (sources : ∀ name ∈ word.support, ExactUpdateDescends context.shadow (operations name)) :
    ¬ (context.Desc operation answer ∧ AnswerPasses P p answer) := by
  rintro ⟨returned, passes⟩
  exact root_word_non_descent binding word operations head multiplicity operation answer
    degree selected onto saturated returned passes
    (word.descends_of_sources context.shadow operations sources)

end SixBirdsSAU.Framework.RootSupport
