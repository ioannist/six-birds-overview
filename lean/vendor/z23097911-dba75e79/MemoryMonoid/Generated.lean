import MemoryMonoid.CurrentTrivial

namespace MemoryMonoid

universe u v w x y

/-- Inductive closure of a generator predicate under identity and chronological
composition. -/
inductive GeneratedBy
    {α : Type u}
    (Generator : Transformation α → Prop) :
    Transformation α → Prop
  | identity : GeneratedBy Generator Transformation.identity
  | generator (g : Transformation α) : Generator g → GeneratedBy Generator g
  | compose {before after : Transformation α} :
      GeneratedBy Generator before →
      GeneratedBy Generator after →
      GeneratedBy Generator (Transformation.comp after before)

namespace GeneratedBy

/-- The generated closure is itself a transformation monoid. -/
def monoid
    {α : Type u}
    (Generator : Transformation α → Prop) :
    TransformationMonoid α where
  Mem := GeneratedBy Generator
  identity_mem := GeneratedBy.identity
  comp_mem := by
    intro before after hBefore hAfter
    exact GeneratedBy.compose hBefore hAfter

/-- Every generated action lies in any transformation monoid containing all
of the generators. -/
theorem subset_of_generators_subset
    {α : Type u}
    {Generator : Transformation α → Prop}
    (Full : TransformationMonoid α)
    (hGenerator : ∀ g, Generator g → Full.Mem g) :
    ∀ {L}, GeneratedBy Generator L → Full.Mem L := by
  intro L hGenerated
  induction hGenerated with
  | identity =>
      exact Full.identity_mem
  | generator g hg =>
      exact hGenerator g hg
  | compose hBefore hAfter ihBefore ihAfter =>
      exact Full.comp_mem ihBefore ihAfter

end GeneratedBy

/-- A catalog is complete for a semantic monoid when every semantic action is
contained in its generated closure. -/
def GeneratorComplete
    {α : Type u}
    (Generator : Transformation α → Prop)
    (Full : TransformationMonoid α) : Prop :=
  ∀ L, Full.Mem L → GeneratedBy Generator L

/-- Under the mandatory generator-subset gate, completeness is equivalent to
extensional equality of the generated and semantic action predicates. -/
theorem generatorComplete_iff_generated_eq_full
    {α : Type u}
    {Generator : Transformation α → Prop}
    (Full : TransformationMonoid α)
    (hGenerator : ∀ g, Generator g → Full.Mem g) :
    GeneratorComplete Generator Full ↔
      ∀ L, GeneratedBy Generator L ↔ Full.Mem L := by
  constructor
  · intro hComplete L
    constructor
    · intro hGenerated
      exact GeneratedBy.subset_of_generators_subset Full hGenerator hGenerated
    · intro hFull
      exact hComplete L hFull
  · intro hEquality L hFull
    exact (hEquality L).2 hFull

/-- Any declared catalog of genuine memory actions generates a submonoid of the
full semantic memory monoid. -/
theorem generatedMemoryAction_is_full
    (T : RouteTransportContract)
    (i : T.Interface)
    {Generator : Transformation (PredictiveQuotient T i) → Prop}
    (hGenerator : ∀ g, Generator g → FullMemoryAction T i g) :
    ∀ {L}, GeneratedBy Generator L → FullMemoryAction T i L := by
  exact GeneratedBy.subset_of_generators_subset
    (fullMemoryMonoid T i) hGenerator

/-- MM-T1: generated memory actions embed in the full semantic memory monoid,
and a generator-completeness certificate is exactly the missing reverse
containment. -/
theorem MM_T1_full_semantic_versus_generated_memory_monoid
    (T : RouteTransportContract)
    (i : T.Interface)
    {Generator : Transformation (PredictiveQuotient T i) → Prop}
    (hGenerator : ∀ g, Generator g → FullMemoryAction T i g) :
    (∀ L, GeneratedBy Generator L → FullMemoryAction T i L) ∧
    (GeneratorComplete Generator (fullMemoryMonoid T i) ↔
      ∀ L, GeneratedBy Generator L ↔ FullMemoryAction T i L) := by
  constructor
  · intro L hGenerated
    exact generatedMemoryAction_is_full T i hGenerator hGenerated
  · exact generatorComplete_iff_generated_eq_full
      (fullMemoryMonoid T i) hGenerator

end MemoryMonoid
