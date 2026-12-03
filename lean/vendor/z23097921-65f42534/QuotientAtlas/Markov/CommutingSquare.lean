import QuotientAtlas.Markov.Lumpability

/-!
# QuotientAtlas.Markov.CommutingSquare

The purely compositional core behind the all-lag theorem.  In the matrix
instantiation, `micro`, `macro`, and `read` are the affine actions of `P`,
`Pbar`, and the quotient matrix `Q` on row distributions.
-/

namespace QuotientAtlas.Markov

universe u v

/-- A commuting quotient square `read ∘ micro = macro ∘ read`. -/
structure OperatorSquare (Micro : Type u) (Macro : Type v) where
  micro : Micro → Micro
  «macro» : Macro → Macro
  read : Micro → Macro
  commutes : ∀ x, read (micro x) = «macro» (read x)

namespace OperatorSquare

/-- Every iterate of a commuting square still commutes. -/
theorem iterate_commutes {Micro : Type u} {Macro : Type v}
    (S : OperatorSquare Micro Macro) :
    ∀ n x,
      S.read ((S.micro^[n]) x) = (S.macro^[n]) (S.read x) := by
  intro n
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      simp only [Function.iterate_succ_apply]
      calc
        S.read ((S.micro^[n]) (S.micro x)) =
            (S.macro^[n]) (S.read (S.micro x)) := ih (S.micro x)
        _ = (S.macro^[n]) (S.macro (S.read x)) := by rw [S.commutes x]

end OperatorSquare

end QuotientAtlas.Markov
