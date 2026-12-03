import EffectiveReceipts.Closure
import Mathlib.Order.ScottContinuity

namespace EffectiveReceipts
universe u v
variable {α : Type u} {ι : Type v}

/-- This union has no hidden inhabitance assumption on the index type. -/
def familyUnion (B : ι → Set α) : Set α := {x | ∃ i, x ∈ B i}

def DirectedFamily (B : ι → Set α) : Prop :=
  ∀ i j, ∃ k, B i ⊆ B k ∧ B j ⊆ B k

/-- A nonempty directed family contains any finite subset of its union in one member. -/
theorem finite_subset_directed_member [DecidableEq α] (B : ι → Set α)
    (hne : Nonempty ι) (hdir : DirectedFamily B) (F : Finset α)
    (hF : ∀ x ∈ F, x ∈ familyUnion B) :
    ∃ i, ∀ x ∈ F, x ∈ B i := by
  classical
  revert hF
  induction F using Finset.induction_on with
  | empty =>
      intro _
      rcases hne with ⟨i⟩
      exact ⟨i, by intro x hx; exact False.elim (Finset.notMem_empty x hx)⟩
  | @insert a S ha ih =>
      intro hF
      obtain ⟨i, hi⟩ := hF a (Finset.mem_insert_self a S)
      obtain ⟨j, hj⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      obtain ⟨k, hik, hjk⟩ := hdir i j
      refine ⟨k, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxs
      · exact hik (hxa.symm ▸ hi)
      · exact hjk (hj x hxs)

theorem oneStep_directed_union (G : RuleSystem α) (B : ι → Set α)
    (hne : Nonempty ι) (hdir : DirectedFamily B) :
    oneStep G (familyUnion B) = familyUnion (fun i => oneStep G (B i)) := by
  classical
  apply Set.ext
  intro r
  constructor
  · rintro ⟨F, hg, hp⟩
    obtain ⟨i, hi⟩ := finite_subset_directed_member B hne hdir F hp
    exact ⟨i, F, hg, hi⟩
  · rintro ⟨i, F, hg, hp⟩
    exact ⟨F, hg, fun x hx => ⟨i, hp x hx⟩⟩

theorem closure_directed_union (G : RuleSystem α) (B : ι → Set α)
    (hne : Nonempty ι) (hdir : DirectedFamily B) :
    closure G (familyUnion B) = familyUnion (fun i => closure G (B i)) := by
  classical
  apply Set.ext
  intro r
  constructor
  · intro hr
    obtain ⟨S, hS, hd⟩ := (closure_finite_character G (familyUnion B) r).mp hr
    obtain ⟨i, hi⟩ := finite_subset_directed_member B hne hdir S hS
    exact ⟨i, closure_mono G hi hd⟩
  · rintro ⟨i, hi⟩
    apply closure_mono G _ hi
    intro x hx
    exact ⟨i, hx⟩

/-- Standard Mathlib Scott continuity follows from the proved finite-support
union law. In particular the standard definition also excludes empty families. -/
theorem closure_scottContinuous (G : RuleSystem α) : ScottContinuous (closure G) := by
  classical
  intro D hne hdir a ha
  let B : {X : Set α // X ∈ D} → Set α := fun i => i.val
  have hn : Nonempty {X : Set α // X ∈ D} := by
    obtain ⟨X, hX⟩ := hne
    exact ⟨⟨X, hX⟩⟩
  have hd : DirectedFamily B := by
    intro i j
    obtain ⟨K, hK, hi, hj⟩ := hdir i.val i.property j.val j.property
    exact ⟨⟨K, hK⟩, hi, hj⟩
  have hu : a = familyUnion B := by
    apply Set.Subset.antisymm
    · apply ha.2
      intro X hX x hx
      exact ⟨⟨X, hX⟩, hx⟩
    · rintro x ⟨i, hi⟩
      exact ha.1 i.property hi
  constructor
  · rintro Y ⟨X, hX, rfl⟩
    exact closure_mono G (ha.1 hX)
  · intro Y hY
    rw [hu, closure_directed_union G B hn hd]
    rintro r ⟨i, hi⟩
    exact hY (Set.mem_image_of_mem (closure G) i.property) hi

end EffectiveReceipts
