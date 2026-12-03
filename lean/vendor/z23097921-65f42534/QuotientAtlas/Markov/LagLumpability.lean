import QuotientAtlas.Markov.CommutingSquare
import QuotientAtlas.Markov.Dirac

/-!
# QuotientAtlas.Markov.LagLumpability

One-step quotient compatibility propagates to every iterate.  Lag-specific
compatibility alone need not recover one-step compatibility; the finite model
module supplies the sharp three-state countermodel.
-/

namespace QuotientAtlas.Markov

universe u v

/-- A declared lag is represented by an iterate of the micro operator. -/
def LagCommutes {Micro : Type u} {Macro : Type v}
    (S : OperatorSquare Micro Macro) (n : Nat) : Prop :=
  ∀ x, S.read ((S.micro^[n]) x) = (S.macro^[n]) (S.read x)

/-- One commuting stochastic quotient square gives every-lag compatibility. -/
theorem oneStep_implies_allLags {Micro : Type u} {Macro : Type v}
    (S : OperatorSquare Micro Macro) :
    ∀ n, LagCommutes S n := by
  intro n x
  exact S.iterate_commutes n x

/-- QAT-T5 positive hierarchy theorem. -/
theorem QAT_T5_one_step_implies_every_lag
    {Micro : Type u} {Macro : Type v}
    (S : OperatorSquare Micro Macro) :
    ∀ n, LagCommutes S n :=
  oneStep_implies_allLags S

end QuotientAtlas.Markov
