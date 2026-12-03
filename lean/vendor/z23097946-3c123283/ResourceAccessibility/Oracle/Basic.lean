import ResourceAccessibility.Oracle.Contracts
import ResourceAccessibility.Language.Model

namespace ResourceAccessibility.Oracle

/-- A common-oracle comparison fixes not merely an oracle value but the query,
answer, and charging conventions under which programs are compared. -/
structure CommonOracleScope where
  oracleId : String
  queryEncodingId : String
  answerEncodingId : String
  queryCostPolicyId : String
  deriving Repr, DecidableEq, BEq

/-- Direct comparison is equality of the whole oracle scope. -/
def DirectlyComparable (a b : CommonOracleScope) : Prop := a = b

/-- A typed query budget. -/
structure QueryBudget where
  bound : Nat
  queryStructure : QueryStructure
  deriving Repr, DecidableEq, BEq

/-- One extensional computation relative to one fixed oracle. -/
structure OracleEvaluation (Input Output Oracle : Type) where
  oracle : Oracle
  run : Input → Output
  oracleQueries : Input → Nat

/-- A query budget is respected pointwise. -/
def WithinBudget {Input Output Oracle : Type}
    (E : OracleEvaluation Input Output Oracle) (b : Nat) : Prop :=
  ∀ x, E.oracleQueries x ≤ b

/-- Query-budget enlargement is monotone while the oracle and evaluator remain
fixed. -/
theorem withinBudget_mono {Input Output Oracle : Type}
    {E : OracleEvaluation Input Output Oracle} {b c : Nat}
    (h : WithinBudget E b) (hbc : b ≤ c) : WithinBudget E c := by
  intro x
  exact Nat.le_trans (h x) hbc

/-- An oracle change is admissible only as identity or through a matching
extension receipt. -/
def OracleChangeAdmissible (source target : CommonOracleScope)
    (receipt : Option OracleExtensionReceipt) : Prop :=
  source = target ∨
    ∃ r, receipt = some r ∧ r.sourceOracleId = source.oracleId ∧
      r.targetOracleId = target.oracleId ∧ r.priced = true

/-- Unequal scopes cannot be compared without a receipt. -/
theorem unequal_scope_requires_receipt
    {source target : CommonOracleScope} (hne : source ≠ target) :
    ¬ OracleChangeAdmissible source target none := by
  intro h
  rcases h with hEq | ⟨r, hr, _, _, _⟩
  · exact hne hEq
  · cases hr

end ResourceAccessibility.Oracle
