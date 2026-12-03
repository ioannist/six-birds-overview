import ResourceAccessibility.Basic

namespace ResourceAccessibility.Oracle

structure OracleInterface where
  Query : Type
  Answer : Type
  answer : Query → Answer
  queryCost : Query → Nat

structure OracleExtensionReceipt where
  sourceOracleId : String
  targetOracleId : String
  extensionId : String
  historicalReceiptId : String
  priced : Bool
  deriving Repr, DecidableEq, BEq

def SameOracle {O : Type} (a b : O) : Prop := a = b

end ResourceAccessibility.Oracle
