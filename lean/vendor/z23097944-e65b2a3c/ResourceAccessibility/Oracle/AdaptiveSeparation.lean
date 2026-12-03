import ResourceAccessibility.Oracle.DecisionTree
import ResourceAccessibility.Oracle.Nonadaptive

namespace ResourceAccessibility.Oracle.AdaptiveSeparation

inductive TriQuery where
  | selector
  | left
  | right
  deriving Repr, DecidableEq, BEq

structure SelectorOracle where
  selector : Bool
  left : Bool
  right : Bool
  deriving Repr, DecidableEq, BEq

def answer (o : SelectorOracle) : TriQuery → Bool
  | .selector => o.selector
  | .left => o.left
  | .right => o.right

/-- The uniform oracle functional asks the selector and then the selected leaf. -/
def target (o : SelectorOracle) : Bool :=
  if o.selector then o.right else o.left

abbrev AdaptiveTree := DecisionTree.Tree Empty TriQuery Bool

def adaptiveCode : AdaptiveTree :=
  .oracleQuery .selector
    (.oracleQuery .left (.leaf false) (.leaf true))
    (.oracleQuery .right (.leaf false) (.leaf true))

def emptyRead : Unit → Empty → Bool := fun _ e => nomatch e

theorem adaptiveCode_correct (o : SelectorOracle) :
    DecisionTree.Tree.eval (emptyRead ()) (answer o) adaptiveCode = target o := by
  cases o with
  | mk s l r => cases s <;> cases l <;> cases r <;> rfl

theorem adaptiveCode_two_queries (o : SelectorOracle) :
    DecisionTree.Tree.oracleCount
      (DecisionTree.Tree.trace (emptyRead ()) (answer o) adaptiveCode) = 2 := by
  cases o with
  | mk s l r => cases s <;> cases l <;> cases r <;> rfl

/-- With no ordinary input variables, a zero-oracle-query execution cannot
distinguish two oracles. -/
theorem eval_eq_of_zero_oracle_trace (code : AdaptiveTree) (o₁ o₂ : SelectorOracle)
    (hzero : DecisionTree.Tree.oracleCount
      (DecisionTree.Tree.trace (emptyRead ()) (answer o₁) code) = 0) :
    DecisionTree.Tree.eval (emptyRead ()) (answer o₁) code =
      DecisionTree.Tree.eval (emptyRead ()) (answer o₂) code := by
  cases code with
  | leaf value => rfl
  | inputQuery var onFalse onTrue => exact nomatch var
  | oracleQuery query onFalse onTrue =>
      simp [DecisionTree.Tree.trace, DecisionTree.Tree.oracleCount] at hzero

/-- Every single oracle coordinate admits two indistinguishable oracle values
on which the selector target differs. -/
theorem query_collision (query : TriQuery) :
    ∃ o₁ o₂ : SelectorOracle,
      answer o₁ query = answer o₂ query ∧ target o₁ ≠ target o₂ := by
  cases query
  · exact ⟨⟨false, false, false⟩, ⟨false, true, false⟩, rfl, by decide⟩
  · exact ⟨⟨true, false, false⟩, ⟨true, false, true⟩, rfl, by decide⟩
  · exact ⟨⟨false, false, false⟩, ⟨false, true, false⟩, rfl, by decide⟩

/-- No adaptive tree that uses at most one oracle query on every execution can
compute the selector target uniformly. -/
theorem no_uniform_adaptive_at_one (code : AdaptiveTree)
    (hBound : ∀ o, DecisionTree.Tree.oracleCount
      (DecisionTree.Tree.trace (emptyRead ()) (answer o) code) ≤ 1) :
    ¬ ∀ o, DecisionTree.Tree.eval (emptyRead ()) (answer o) code = target o := by
  intro hCorrect
  cases code with
  | leaf value =>
      let o₁ : SelectorOracle := ⟨false, false, false⟩
      let o₂ : SelectorOracle := ⟨false, true, false⟩
      have hTargets : target o₁ = target o₂ :=
        (hCorrect o₁).symm.trans (hCorrect o₂)
      exact (by decide : target o₁ ≠ target o₂) hTargets
  | inputQuery var onFalse onTrue => exact nomatch var
  | oracleQuery query onFalse onTrue =>
      obtain ⟨o₁, o₂, hAnswer, hTarget⟩ := query_collision query
      have hEval :
          DecisionTree.Tree.eval (emptyRead ()) (answer o₁)
              (.oracleQuery query onFalse onTrue) =
            DecisionTree.Tree.eval (emptyRead ()) (answer o₂)
              (.oracleQuery query onFalse onTrue) := by
        cases hquery : answer o₁ query with
        | false =>
            have hquery₂ : answer o₂ query = false := hAnswer.symm.trans hquery
            have hzero : DecisionTree.Tree.oracleCount
                (DecisionTree.Tree.trace (emptyRead ()) (answer o₁) onFalse) = 0 := by
              have h := hBound o₁
              simpa [DecisionTree.Tree.trace, DecisionTree.Tree.oracleCount, hquery] using h
            simpa [DecisionTree.Tree.eval, hquery, hquery₂] using
              eval_eq_of_zero_oracle_trace onFalse o₁ o₂ hzero
        | true =>
            have hquery₂ : answer o₂ query = true := hAnswer.symm.trans hquery
            have hzero : DecisionTree.Tree.oracleCount
                (DecisionTree.Tree.trace (emptyRead ()) (answer o₁) onTrue) = 0 := by
              have h := hBound o₁
              simpa [DecisionTree.Tree.trace, DecisionTree.Tree.oracleCount, hquery] using h
            simpa [DecisionTree.Tree.eval, hquery, hquery₂] using
              eval_eq_of_zero_oracle_trace onTrue o₁ o₂ hzero
      exact hTarget ((hCorrect o₁).symm.trans (hEval.trans (hCorrect o₂)))

/-- Every uniformly correct adaptive selector tree has an execution using at
least two oracle queries. -/
theorem adaptive_correct_requires_two (code : AdaptiveTree)
    (hCorrect : ∀ o,
      DecisionTree.Tree.eval (emptyRead ()) (answer o) code = target o) :
    ∃ o, 2 ≤ DecisionTree.Tree.oracleCount
      (DecisionTree.Tree.trace (emptyRead ()) (answer o) code) := by
  by_contra hExists
  have hBound : ∀ o, DecisionTree.Tree.oracleCount
      (DecisionTree.Tree.trace (emptyRead ()) (answer o) code) ≤ 1 := by
    intro o
    have hNot : ¬ 2 ≤ DecisionTree.Tree.oracleCount
        (DecisionTree.Tree.trace (emptyRead ()) (answer o) code) := by
      intro hTwo
      exact hExists ⟨o, hTwo⟩
    exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hNot)
  exact no_uniform_adaptive_at_one code hBound hCorrect

structure TwoNonadaptive where
  first : TriQuery
  second : TriQuery
  decide : Bool → Bool → Bool

namespace TwoNonadaptive

def eval (p : TwoNonadaptive) (o : SelectorOracle) : Bool :=
  p.decide (answer o p.first) (answer o p.second)

end TwoNonadaptive

theorem no_uniform_of_collision (p : TwoNonadaptive)
    (o₁ o₂ : SelectorOracle)
    (hFirst : answer o₁ p.first = answer o₂ p.first)
    (hSecond : answer o₁ p.second = answer o₂ p.second)
    (hTarget : target o₁ ≠ target o₂) :
    ¬ ∀ o, p.eval o = target o := by
  intro hall
  have hEval : p.eval o₁ = p.eval o₂ := by
    simp [TwoNonadaptive.eval, hFirst, hSecond]
  have hTargets : target o₁ = target o₂ :=
    (hall o₁).symm.trans (hEval.trans (hall o₂))
  exact hTarget hTargets

/-- No fixed two-query nonadaptive program computes the selector functional
for every oracle.  The proof is the finite omitted-coordinate adversary. -/
theorem no_two_query_nonadaptive (p : TwoNonadaptive) :
    ¬ ∀ o, p.eval o = target o := by
  rcases p with ⟨q₁, q₂, decide⟩
  cases q₁ <;> cases q₂
  · exact no_uniform_of_collision
      ⟨.selector, .selector, decide⟩
      ⟨false, false, false⟩ ⟨false, true, false⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.selector, .left, decide⟩
      ⟨true, false, false⟩ ⟨true, false, true⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.selector, .right, decide⟩
      ⟨false, false, false⟩ ⟨false, true, false⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.left, .selector, decide⟩
      ⟨true, false, false⟩ ⟨true, false, true⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.left, .left, decide⟩
      ⟨true, false, false⟩ ⟨true, false, true⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.left, .right, decide⟩
      ⟨false, false, true⟩ ⟨true, false, true⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.right, .selector, decide⟩
      ⟨false, false, false⟩ ⟨false, true, false⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.right, .left, decide⟩
      ⟨false, false, true⟩ ⟨true, false, true⟩ rfl rfl (by decide)
  · exact no_uniform_of_collision
      ⟨.right, .right, decide⟩
      ⟨false, false, false⟩ ⟨false, true, false⟩ rfl rfl (by decide)

/-- Three nonadaptive queries suffice by reading the full oracle triple. -/
def threeQueryProgram : Nonadaptive.Program Unit TriQuery Bool where
  queries := fun _ => [.selector, .left, .right]
  decide := fun _ answers =>
    match answers with
    | s :: l :: r :: _ => if s then r else l
    | _ => false

theorem threeQueryProgram_correct (o : SelectorOracle) :
    threeQueryProgram.eval (answer o) () = target o := by
  cases o with
  | mk s l r => cases s <;> cases l <;> cases r <;> rfl

theorem threeQueryProgram_count :
    threeQueryProgram.queryCount () = 3 := by rfl

/-- Exact adaptive/nonadaptive landing separation. -/
theorem adaptive_two_nonadaptive_three_separation :
    (∀ o, DecisionTree.Tree.eval (emptyRead ()) (answer o) adaptiveCode = target o) ∧
    (∀ o, DecisionTree.Tree.oracleCount
      (DecisionTree.Tree.trace (emptyRead ()) (answer o) adaptiveCode) = 2) ∧
    (∀ code : AdaptiveTree,
      (∀ o, DecisionTree.Tree.eval (emptyRead ()) (answer o) code = target o) →
        ∃ o, 2 ≤ DecisionTree.Tree.oracleCount
          (DecisionTree.Tree.trace (emptyRead ()) (answer o) code)) ∧
    (∀ p : TwoNonadaptive, ¬ ∀ o, p.eval o = target o) ∧
    (∀ o, threeQueryProgram.eval (answer o) () = target o) := by
  exact ⟨adaptiveCode_correct, adaptiveCode_two_queries,
    adaptive_correct_requires_two, no_two_query_nonadaptive,
    threeQueryProgram_correct⟩

end ResourceAccessibility.Oracle.AdaptiveSeparation
