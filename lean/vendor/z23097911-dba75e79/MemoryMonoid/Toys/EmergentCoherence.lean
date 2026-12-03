import MemoryMonoid.EmergentCoherence
import Lean.Elab.Tactic.Omega

namespace MemoryMonoid.Toys

inductive CoherenceState where
  | a
  | b
  | c
  | d
  deriving DecidableEq, Repr, Fintype

/-- First idempotent generator: collapse `a,c` to `c` and `b,d` to `d`. -/
def coherenceE : Transformation CoherenceState
  | .a => .c
  | .b => .d
  | .c => .c
  | .d => .d

/-- Second idempotent generator: collapse `a,d` to `a` and `b,c` to `b`. -/
def coherenceF : Transformation CoherenceState
  | .a => .a
  | .b => .b
  | .c => .b
  | .d => .a

/-- Apply `coherenceE` first and `coherenceF` second. -/
def coherenceComposite : Transformation CoherenceState :=
  Transformation.comp coherenceF coherenceE

/-- The square of the period-two composite; this is the local group identity. -/
def coherenceUnit : Transformation CoherenceState :=
  Transformation.comp coherenceComposite coherenceComposite

@[simp] theorem coherenceE_idempotent :
    Transformation.comp coherenceE coherenceE = coherenceE := by
  funext x
  cases x <;> rfl

@[simp] theorem coherenceF_idempotent :
    Transformation.comp coherenceF coherenceF = coherenceF := by
  funext x
  cases x <;> rfl

@[simp] theorem coherenceComposite_values :
    coherenceComposite CoherenceState.a = CoherenceState.b ∧
    coherenceComposite CoherenceState.b = CoherenceState.a ∧
    coherenceComposite CoherenceState.c = CoherenceState.b ∧
    coherenceComposite CoherenceState.d = CoherenceState.a := by
  exact ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem coherenceUnit_values :
    coherenceUnit CoherenceState.a = CoherenceState.a ∧
    coherenceUnit CoherenceState.b = CoherenceState.b ∧
    coherenceUnit CoherenceState.c = CoherenceState.a ∧
    coherenceUnit CoherenceState.d = CoherenceState.b := by
  exact ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem coherenceUnit_idempotent :
    Transformation.comp coherenceUnit coherenceUnit = coherenceUnit := by
  funext x
  cases x <;> rfl

@[simp] theorem coherenceUnit_left :
    Transformation.comp coherenceUnit coherenceComposite =
      coherenceComposite := by
  funext x
  cases x <;> rfl

@[simp] theorem coherenceUnit_right :
    Transformation.comp coherenceComposite coherenceUnit =
      coherenceComposite := by
  funext x
  cases x <;> rfl

@[simp] theorem coherenceComposite_square :
    Transformation.comp coherenceComposite coherenceComposite =
      coherenceUnit := rfl

/-- Exact `(1,1)` certificate for the first generator. -/
def coherenceEHeightPeriod : HeightPeriodCertificate coherenceE where
  height := 1
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | b =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | c =>
        constructor <;> intro _ <;> exact ⟨CoherenceState.c, rfl⟩
    | d =>
        constructor <;> intro _ <;> exact ⟨CoherenceState.d, rfl⟩
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    intro hStable
    have hx : ImageAt coherenceE 0 CoherenceState.a := ⟨CoherenceState.a, rfl⟩
    rcases (hStable CoherenceState.a).mp hx with ⟨y, hy⟩
    cases y <;> cases hy
  period_minimal := by
    intro p hp hlt
    omega

/-- Exact `(1,1)` certificate for the second generator. -/
def coherenceFHeightPeriod : HeightPeriodCertificate coherenceF where
  height := 1
  period := 1
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a =>
        constructor <;> intro _ <;> exact ⟨CoherenceState.a, rfl⟩
    | b =>
        constructor <;> intro _ <;> exact ⟨CoherenceState.b, rfl⟩
    | c =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | d =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    intro hStable
    have hx : ImageAt coherenceF 0 CoherenceState.c := ⟨CoherenceState.c, rfl⟩
    rcases (hStable CoherenceState.c).mp hx with ⟨y, hy⟩
    cases y <;> cases hy
  period_minimal := by
    intro p hp hlt
    omega

/-- Exact `(1,2)` certificate for the generated composite. -/
def coherenceCompositeHeightPeriod :
    HeightPeriodCertificate coherenceComposite where
  height := 1
  period := 2
  period_pos := by omega
  image_stable := by
    intro x
    cases x with
    | a =>
        constructor
        · intro _
          exact ⟨CoherenceState.a, rfl⟩
        · intro _
          exact ⟨CoherenceState.b, rfl⟩
    | b =>
        constructor
        · intro _
          exact ⟨CoherenceState.b, rfl⟩
        · intro _
          exact ⟨CoherenceState.a, rfl⟩
    | c =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
    | d =>
        constructor <;> intro hx <;>
          rcases hx with ⟨y, hy⟩ <;> cases y <;> cases hy
  recurrence := by
    funext x
    cases x <;> rfl
  height_minimal := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    intro hStable
    have hx : ImageAt coherenceComposite 0 CoherenceState.c :=
      ⟨CoherenceState.c, rfl⟩
    rcases (hStable CoherenceState.c).mp hx with ⟨y, hy⟩
    cases y <;> cases hy
  period_minimal := by
    intro p hp hlt hrec
    have hp1 : p = 1 := by omega
    subst p
    have hx := congrFun hrec CoherenceState.a
    cases hx

/-- The two frozen generators. -/
def CoherenceGenerator (L : Transformation CoherenceState) : Prop :=
  L = coherenceE ∨ L = coherenceF

/-- The generated action monoid of the positive control. -/
def coherenceGeneratedMonoid : TransformationMonoid CoherenceState :=
  GeneratedBy.monoid CoherenceGenerator

/-- Each frozen generator belongs to the catalog. -/
theorem coherenceE_generator : CoherenceGenerator coherenceE := Or.inl rfl

theorem coherenceF_generator : CoherenceGenerator coherenceF := Or.inr rfl

/-- The period-two action is a word in the two idempotent generators. -/
theorem coherenceComposite_generated :
    GeneratedBy CoherenceGenerator coherenceComposite := by
  exact GeneratedBy.compose
    (GeneratedBy.generator coherenceE coherenceE_generator)
    (GeneratedBy.generator coherenceF coherenceF_generator)

/-- The local identity is generated by applying the composite twice. -/
theorem coherenceUnit_generated :
    GeneratedBy CoherenceGenerator coherenceUnit := by
  exact GeneratedBy.compose coherenceComposite_generated
    coherenceComposite_generated

/-- The generated composite is a certified periodic element. -/
theorem coherenceComposite_periodic :
    PeriodicElement coherenceGeneratedMonoid coherenceComposite := by
  exact ⟨coherenceComposite_generated,
    coherenceCompositeHeightPeriod, by decide⟩

/-- The explicit two-element local group generated by the composite. -/
def coherenceLocalGroup : LocalGroupWitness coherenceGeneratedMonoid where
  Carrier := fun L => L = coherenceUnit ∨ L = coherenceComposite
  unit := coherenceUnit
  unit_carrier := Or.inl rfl
  carrier_mem := by
    intro L hL
    rcases hL with rfl | rfl
    · exact coherenceUnit_generated
    · exact coherenceComposite_generated
  comp_carrier := by
    intro before after hBefore hAfter
    rcases hBefore with rfl | rfl <;>
      rcases hAfter with rfl | rfl
    · exact Or.inl coherenceUnit_idempotent
    · exact Or.inr coherenceUnit_right
    · exact Or.inr coherenceUnit_left
    · exact Or.inl coherenceComposite_square
  unit_left := by
    intro L hL
    rcases hL with rfl | rfl
    · exact coherenceUnit_idempotent
    · exact coherenceUnit_left
  unit_right := by
    intro L hL
    rcases hL with rfl | rfl
    · exact coherenceUnit_idempotent
    · exact coherenceUnit_right
  inverse := fun L => L
  inverse_carrier := by
    intro L hL
    exact hL
  inverse_left := by
    intro L hL
    rcases hL with rfl | rfl
    · exact coherenceUnit_idempotent
    · exact coherenceComposite_square
  inverse_right := by
    intro L hL
    rcases hL with rfl | rfl
    · exact coherenceUnit_idempotent
    · exact coherenceComposite_square

/-- The local group contains its period-two element. -/
theorem coherenceLocalGroup_nontrivial : coherenceLocalGroup.Nontrivial := by
  refine ⟨coherenceComposite, Or.inr rfl, ?_⟩
  intro h
  have hx := congrFun h CoherenceState.a
  cases hx

/-- Both generators are globally singular. -/
theorem coherenceGenerators_singular :
    ∀ g, CoherenceGenerator g → Singular g := by
  intro g hg
  rcases hg with rfl | rfl <;> unfold Singular <;> decide

/-- The generated local group is necessarily carried by a proper surviving
image because every primitive generator is globally singular. -/
theorem coherenceLocalGroup_localized :
    Singular coherenceLocalGroup.unit ∧
      ∀ L, coherenceLocalGroup.Carrier L → Singular L := by
  exact nontrivial_generated_localGroup_localized
    coherenceGenerators_singular coherenceLocalGroup
    coherenceLocalGroup_nontrivial

/-- Proof-carrying positive certificate for the exact control. -/
def coherenceCertificate :
    IdempotentGeneratedCoherenceCertificate CoherenceGenerator where
  first := coherenceE
  second := coherenceF
  first_generator := coherenceE_generator
  second_generator := coherenceF_generator
  first_idempotent := coherenceE_idempotent
  second_idempotent := coherenceF_idempotent
  localGroup := coherenceLocalGroup
  localGroup_nontrivial := coherenceLocalGroup_nontrivial

/-- MCM-05: two individually idempotent and period-one generators create a
period-two local group only after composition. -/
theorem MCM_05_four_state_idempotent_generated_coherence :
    Transformation.comp coherenceE coherenceE = coherenceE ∧
    Transformation.comp coherenceF coherenceF = coherenceF ∧
    coherenceEHeightPeriod.period = 1 ∧
    coherenceFHeightPeriod.period = 1 ∧
    GeneratedBy CoherenceGenerator coherenceComposite ∧
    coherenceCompositeHeightPeriod.height = 1 ∧
    coherenceCompositeHeightPeriod.period = 2 ∧
    HasNontrivialLocalGroup coherenceGeneratedMonoid := by
  exact ⟨coherenceE_idempotent, coherenceF_idempotent, rfl, rfl,
    coherenceComposite_generated, rfl, rfl,
    ⟨coherenceLocalGroup, coherenceLocalGroup_nontrivial⟩⟩

end MemoryMonoid.Toys
