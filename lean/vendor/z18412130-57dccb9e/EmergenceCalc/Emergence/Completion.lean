import EmergenceCalc.Emergence.Lens

namespace EmergenceCalc

noncomputable section

variable {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]

/-- Section axiom for a right inverse of `Q_f`. -/
def SectionAxiom (f : Z → X) (U : PMF X → PMF Z) : Prop :=
  ∀ ν : PMF X, Q_f f (U ν) = ν

/-- Completion operator `E(μ) = U (Q_f μ)`. -/
def E (f : Z → X) (U : PMF X → PMF Z) : PMF Z → PMF Z :=
  fun μ => U (Q_f f μ)

lemma E_idempotent (f : Z → X) (U : PMF X → PMF Z)
    (h : SectionAxiom f U) (μ : PMF Z) :
    E f U (E f U μ) = E f U μ := by
  unfold E
  have : Q_f f (U (Q_f f μ)) = Q_f f μ := h (Q_f f μ)
  simpa [this]

/-- A section preserves the retained state, not just its packaged image. -/
lemma Q_f_E (f : Z → X) (U : PMF X → PMF Z)
    (h : SectionAxiom f U) (μ : PMF Z) : Q_f f (E f U μ) = Q_f f μ :=
  h (Q_f f μ)

lemma U_injective (f : Z → X) (U : PMF X → PMF Z)
    (h : SectionAxiom f U) : Function.Injective U := by
  intro ν ν' heq
  have := congrArg (Q_f f) heq
  simpa only [h ν, h ν'] using this

/-- Dynamics followed by packaging. Applying this twice advances time twice. -/
def E_dynamics (f : Z → X) (U : PMF X → PMF Z)
    (T : PMF Z → PMF Z) : PMF Z → PMF Z := E f U ∘ T

/-- With exact macro descent, timescale packaging is idempotent exactly when
the macro evolution is idempotent. A section or commutation alone is insufficient. -/
theorem E_dynamics_idempotent_iff (f : Z → X) (U : PMF X → PMF Z)
    (T : PMF Z → PMF Z) (S : PMF X → PMF X)
    (h : SectionAxiom f U)
    (hQ : ∀ μ, Q_f f (T μ) = S (Q_f f μ)) :
    (∀ μ, E_dynamics f U T (E_dynamics f U T μ) = E_dynamics f U T μ) ↔
      (∀ ν, S (S ν) = S ν) := by
  have hsection : ∀ ν, Q_f f (U ν) = ν := h
  have hform (μ : PMF Z) : E_dynamics f U T μ = U (S (Q_f f μ)) := by
    simp only [E_dynamics, Function.comp_apply, E, hQ]
  constructor
  · intro hi ν
    have heq := hi (U ν)
    simp only [hform, hsection] at heq
    exact U_injective f U h heq
  · intro hi μ
    simp only [hform, hsection, hi]

end

end EmergenceCalc
