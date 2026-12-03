/-!
SAU theory statement targets.

This layer gives each non-prose LaTeX item a Lean-facing declaration before
proof modules discharge those declarations.
-/

namespace SixBirdsSAU
namespace Theory

structure SourceRef where
  latexLabel : String
  statementHash : String
  sourceFile : String
  envKind : String
  deriving Repr

inductive StatementKind where
  | definition
  | theoremLike
  deriving DecidableEq, Repr

inductive StatementCoverage where
  | localDefinition
  | definitionMetadata
  | localStatement
  | hypothesisBacked
  | assumptionBacked
  | directProof
  | computationalProof
  | definitionalProof
  | projectionOverRecord
  deriving DecidableEq, Repr

structure ObligationContext where
  holds : SourceRef → Prop

def OpenObligation (ctx : ObligationContext) (ref : SourceRef) : Prop :=
  ctx.holds ref

structure DefinitionTarget where
  ref : SourceRef
  realizedBy : String
  deriving Repr

structure TranslatedItem where
  ref : SourceRef
  leanDecl : String
  kind : StatementKind
  coverage : StatementCoverage
  deriving Repr

end Theory
end SixBirdsSAU
