import PublicObjectivity.Structures

namespace PublicObjectivity.General

universe u v w x

theorem pooled_eq_iff {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (a b : W) :
    pooled F a = pooled F b ↔ publicKernel F a b := by
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    funext t
    exact h t.1 t.2

/-- D4-T0.1: target identifiability is exactly separation of every
target-different pair by a lawful public test. -/
theorem T0_1_identifiable_iff_separators {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F : PublicTestSet D)
    {T : Type*} (p : W → T) :
    Identifiable F p ↔
      ∀ a b, p a ≠ p b → (TSep F a b).Nonempty := by
  classical
  constructor
  · intro h a b hp
    by_contra hnone
    have hker : publicKernel F a b := by
      intro t ht
      by_contra hne
      exact hnone ⟨t, Finset.mem_filter.mpr ⟨ht, hne⟩⟩
    exact hp (h a b hker)
  · intro h a b hker
    by_contra hp
    obtain ⟨t, ht⟩ := h a b hp
    exact (Finset.mem_filter.mp ht).2 (hker t (Finset.mem_filter.mp ht).1)

/-- D4-T0.1: the target factors uniquely through the reached pooled
readouts. -/
theorem T0_1_unique_factor {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) {T : Type*} (p : W → T)
    (hident : Identifiable F p) :
    _root_.ExistsUnique (fun h : Set.range (pooled F) → T =>
      ∀ a : W, h ⟨pooled F a, ⟨a, rfl⟩⟩ = p a) := by
  classical
  let h : Set.range (pooled F) → T :=
    fun y => p (Classical.choose y.2)
  have hfac : ∀ a : W, h ⟨pooled F a, ⟨a, rfl⟩⟩ = p a := by
    intro a
    apply hident
    exact (pooled_eq_iff F _ _).mp (Classical.choose_spec
      (show pooled F a ∈ Set.range (pooled F) from ⟨a, rfl⟩))
  refine ⟨h, hfac, ?_⟩
  intro h' hh'
  funext y
  obtain ⟨a, ha⟩ := y.2
  have hy : y = ⟨pooled F a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
  rw [hy, hh' a, hfac a]

/-- D4-T0.1/L1: D4's public kernel is P1's fiber-constancy predicate,
so the imported factorization theorem applies to the dependent readout. -/
theorem T0_1_L1_adapter {W I Test : Type} {U : I → Type}
    [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) {T : Type} (p : W → T) :
    Identifiable F p ↔ LessMore.FactorsThrough (pooled F) p := by
  have h : Identifiable F p ↔ LessMore.FiberConstant (pooled F) p := by
    constructor
    · intro hi a b heq
      exact hi a b ((pooled_eq_iff F a b).mp heq)
    · intro hi a b hker
      exact hi a b ((pooled_eq_iff F a b).mpr hker)
  exact h.trans (LessMore.fiberConstant_iff_factorsThrough (pooled F) p)

/-- D4-T0.2: the pooled readout is the vector of lawful public record
values, after each declared field identification. -/
theorem T0_2_recorded_pooled {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] (D : LawfulTests W I U Test)
    (F : PublicTestSet D) (a : W) :
    (fun t : ↑F.tests =>
      Eq.mp (D.fieldIdentification t.1) (D.bridge t.1 (D.raw t.1 a))) =
      pooled F a := by
  funext t
  exact D.recorded_eq_measurand t.1 a

end PublicObjectivity.General
