import SixBirdsSAU.Framework.Certificate
import Mathlib.Logic.Function.Iterate

/-!
Root/composite profiles for the original exact-update context. The selected
expression, rather than a replacement bridge, must be the indicated power.
The acceptance and audit predicates remain those of the original input and
answer. This represents the endomap fragment of the source profile definition;
it does not supply arbitrary native instrument recognition.
-/

namespace SixBirdsSAU.Framework.RootProfile

/-- A power is selected at this actual update, with the original audited return. -/
def At {P : LowerProblemProfile} {p : P.Problem} (B : UpdateContext P p)
    (U : B.State → B.State) (a : Ans0 P p) (n : ℕ) : Prop :=
  2 ≤ n ∧ B.NonDesc U ∧ B.expression U = U^[n] ∧ B.AuditedReturn U a

/-- The exponent need not be minimal or unique. -/
def HasProfile {P : LowerProblemProfile} {p : P.Problem} (B : UpdateContext P p)
    (U : B.State → B.State) (a : Ans0 P p) : Prop :=
  ∃ n, At B U a n

theorem power_descends {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p} {n : ℕ}
    (h : At B U a n) :
    ∀ x, B.shadow (U^[n] x) = B.lowerReturn a (B.shadow x) := by
  intro x
  rw [← h.2.2.1]
  exact h.2.2.2.1 x

/-- Iterated raw descent follows from one commuting diagram. No higher-power
acceptance or gate permission is inferred. -/
theorem iterate_descends {X : Type u} {Y : Type v} (q : X → Y)
    (V : X → X) (lower : Y → Y)
    (commutes : ∀ x, q (V x) = lower (q x)) (k : ℕ) :
    ∀ x, q (V^[k] x) = lower^[k] (q x) := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply', commutes, ih,
      Function.iterate_succ_apply']

theorem multiple_power_descends {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p} {n : ℕ}
    (h : At B U a n) (k : ℕ) :
    ∀ x, B.shadow (U^[n * k] x) = (B.lowerReturn a)^[k] (B.shadow x) := by
  rw [Function.iterate_mul]
  exact iterate_descends B.shadow (U^[n]) (B.lowerReturn a) (power_descends h) k

theorem lower_readout_unique_on_image {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p} {n : ℕ}
    (h : At B U a n) (lower : B.Lower → B.Lower)
    (commutes : ∀ x, B.shadow (U^[n] x) = lower (B.shadow x))
    (y : B.Lower) (inImage : ∃ x, B.shadow x = y) :
    B.lowerReturn a y = lower y :=
  descended_update_unique_on_image B.shadow (U^[n]) (B.lowerReturn a) lower
    (power_descends h) commutes y inImage

theorem first_power_cannot_return {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (hidden : B.NonDesc U) (selected : B.expression U = U^[1]) :
    ¬ B.AuditedReturn U a := by
  intro returned
  apply hidden
  refine ⟨B.lowerReturn a, ?_⟩
  intro x
  have equation := returned.1 x
  simpa only [selected, Function.iterate_one] using equation

theorem descending_generator_blocks {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (descends : ExactUpdateDescends B.shadow U) : ¬ HasProfile B U a := by
  rintro ⟨n, h⟩
  exact h.2.1 descends

theorem failed_audit_blocks {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (failed : ¬ B.AuditPasses U a) : ¬ HasProfile B U a := by
  rintro ⟨n, h⟩
  exact failed h.2.2.2.2.2

/-- Saturation and strictness are additional obligations, not consequences of
the root/composite shape for an arbitrary promoted view and lower problem. -/
def certificate {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p} {n : ℕ}
    (h : At B U a n) (saturated : ProfileSaturated P p)
    (strict : Strict B.shadow B.promotedView) : ProofPackage B U a where
  saturation := saturated
  strictness := strict
  nonDescent := h.2.1
  auditedDescent := h.2.2.2
  resolution := h.2.2.2.2.1
  audit := h.2.2.2.2.2

theorem from_certificate {P : LowerProblemProfile} {p : P.Problem}
    {B : UpdateContext P p} {U : B.State → B.State} {a : Ans0 P p}
    (W : ProofPackage B U a) (n : ℕ) (bound : 2 ≤ n)
    (selected : B.expression U = U^[n]) : At B U a n :=
  ⟨bound, W.nonDescent, selected, W.auditedDescent⟩

end SixBirdsSAU.Framework.RootProfile
