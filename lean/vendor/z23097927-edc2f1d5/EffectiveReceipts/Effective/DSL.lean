import EffectiveReceipts.Effective.Generated
namespace EffectiveReceipts.Effective.DSL
open OracleCode

def ident : Prim := .pair .left .right

def guard (c p : Prim) : Prim :=
  .comp (.prec .zero (.comp p .left)) (.pair ident (.comp Generated.nonzero c))

/-- Lazy conditional: only the selected body can issue oracle queries. -/
def choose (c yes no : Prim) : Prim :=
  .comp Generated.add (.pair (guard c yes) (guard (.comp Generated.iszero c) no))

/-- Counter-erasing iteration. Step input is pair(originalInput,previousState). -/
def iterate (initial step bound : Prim) : Prim :=
  .comp (.prec initial (.comp step (.pair .left (.comp .right .right))))
    (.pair ident bound)

end EffectiveReceipts.Effective.DSL
