import LadderCompose.FiniteSum

open scoped BigOperators

namespace LadderCompose

/-- A row whose total signed mass is zero. -/
def ZeroTotal [Fintype α] (r : Row α) : Prop := rowMass r = 0

@[simp] theorem zeroTotal_zero [Fintype α] : ZeroTotal (zeroRow α) := by
  simp [ZeroTotal, rowMass, zeroRow]

end LadderCompose
