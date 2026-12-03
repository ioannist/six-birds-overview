import TypedWhy.Basic
namespace TypedWhy

inductive StepKind where
  | internal | acquisition | selection | revision
  deriving DecidableEq, Repr

structure EventPayload where
  eventId : Nat
  context : ContextKey
  kind : StepKind
  acquisition : Bool
  sources : List SourceRef
  residualIds : List Nat
  nonclaims : List String
  deriving DecidableEq, Repr

/-- Sources/order are retained; source count does not define payment. -/
def AppendOnly {E : Type} (old new : List E) : Prop :=
  ∃ suffix, new = old ++ suffix

theorem append_is_appendOnly {E : Type} (old suffix : List E) :
    AppendOnly old (old ++ suffix) := ⟨suffix, rfl⟩

theorem appendOnly_refl {E : Type} (old : List E) : AppendOnly old old := by
  exact ⟨[], (List.append_nil old).symm⟩

end TypedWhy
