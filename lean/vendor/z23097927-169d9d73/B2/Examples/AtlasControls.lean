import B2.CertificateAtlas
import B2.Representation
import Lean.Elab.Tactic.Omega

/-! Four economical actual countermodels, not sixteen assumed independent flags.
They all use reset-to-zero on Fin 2. Each changes one actual task field. This
classifies positive-conjunctive entailment over the unrestricted raw task type;
it is NOT a statement that the constructed Birth subclass has the same atlas. -/
namespace B2.Examples.Atlas
open Certificates CertificateAtlas

def signature : Signature := ⟨1,1,fun _ => 2⟩
abbrev Bit := Fin 2

def command : signature.Command := ⟨0, by decide⟩
def observation : signature.Observation := ⟨0, by decide⟩
def zeroValue : signature.Value observation := ⟨0, by decide⟩

def reset : System signature Bit where
  step := fun _ _ => some 0
  read := fun _ x => x

def presentation : Presentation signature := ⟨2,reset⟩
def source : SourceRef := ⟨0,0⟩
def resetLaw : Formula signature := .readEq [command] observation zeroValue

def initialPresentation : Fin presentation.states := ⟨0, by simp [presentation]⟩

def base : Task signature Bit Bit Bit where
  presentation := presentation
  formation := ⟨fun s p => s = source ∧ p = presentation, fun _ _ _ => False⟩
  allowedFormationSource := fun _ => True
  lawScope := fun _ => True
  claims := fun p => p = resetLaw
  runtime := reset
  invariant := fun _ => True
  encode := fun x => some ⟨x,True.intro⟩
  decode := Subtype.val
  initialSpec := some initialPresentation
  initialRuntime := some 0
  requiredPermissions := fun _ => []
  availablePermission := fun _ => False
  requiredSources := fun _ => []
  availableSource := fun _ => False
  inputScope := fun _ => True
  inputState := some
  request := fun _ => [command]
  extract := fun _ x => some x
  target := fun _ => 0

def packet (T : Task signature Bit Bit Bit) : Packet T :=
  ⟨.start source presentation⟩

def noGenesis : Task signature Bit Bit Bit :=
  {base with allowedFormationSource := fun _ => False}

def noValidity : Task signature Bit Bit Bit :=
  {base with claims := fun p => p = .neg .truth}

/-- The Task's submitted initial state is missing, even though applications
have their own actual input states. R and A do not bind the same input fields. -/
def noRealization : Task signature Bit Bit Bit :=
  {base with initialSpec := none}

/-- Same correct reset implementation, but the independent target is identity.
Failure at input 1 is not a failure of the interpreter. -/
def noApplication : Task signature Bit Bit Bit :=
  {base with target := id}

theorem base_genesis : RawGenesis base (packet base) := by
  simp [RawGenesis,packet,base,ChecksFormation,FormationTrace.last]

theorem base_validity : RawValidity base := by
  refine ⟨⟨initialPresentation,True.intro⟩,?_⟩
  intro x _ p hp
  change p = resetLaw at hp
  subst p
  exact ⟨initialPresentation,rfl,rfl⟩

theorem base_realization : RawRealization base := by
  refine ⟨⟨initialPresentation,⟨(0 : Bit),True.intro⟩,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · simp [PermissionSourceOK,base]
  · intro x
    exact ⟨⟨x,True.intro⟩,rfl,rfl⟩
  · intro a c
    exact ⟨True.intro,rfl⟩
  · intro i c
    rfl

theorem base_application : RawApplication base := by
  refine ⟨⟨0,True.intro⟩,?_⟩
  intro i _
  exact ⟨i,0,rfl,True.intro,rfl,rfl⟩

theorem noGenesis_facts :
    ¬ RawGenesis noGenesis (packet noGenesis) ∧ RawValidity noGenesis ∧
      RawRealization noGenesis ∧ RawApplication noGenesis := by
  refine ⟨?_,base_validity,base_realization,base_application⟩
  simp [RawGenesis,noGenesis,packet,ChecksFormation]

theorem noValidity_facts :
    RawGenesis noValidity (packet noValidity) ∧ ¬ RawValidity noValidity ∧
      RawRealization noValidity ∧ RawApplication noValidity := by
  refine ⟨base_genesis,?_,base_realization,base_application⟩
  intro h
  have bad := h.2 (0 : Bit) True.intro (.neg .truth) rfl
  exact bad True.intro

theorem noRealization_facts :
    RawGenesis noRealization (packet noRealization) ∧ RawValidity noRealization ∧
      ¬ RawRealization noRealization ∧ RawApplication noRealization := by
  refine ⟨base_genesis,base_validity,?_,base_application⟩
  intro h
  obtain ⟨x,c,hx,_,_⟩ := h.1
  cases hx

theorem noApplication_facts :
    RawGenesis noApplication (packet noApplication) ∧ RawValidity noApplication ∧
      RawRealization noApplication ∧ ¬ RawApplication noApplication := by
  refine ⟨base_genesis,base_validity,base_realization,?_⟩
  intro h
  obtain ⟨c,d,hc,_,hw,ht⟩ := h.2 (1 : Bit) True.intro
  have zero : d = (0 : Bit) := by
    simpa [noApplication,base,reset,run] using hw.symm
  have one : d = (1 : Bit) := by
    simpa [noApplication,base] using ht
  have impossible : (0 : Bit) = 1 := zero.symm.trans one
  exact (by decide : (0 : Bit) ≠ 1) impossible

/-- Includes all raw Task values of these fixed types, not just the factory's
admitted/faithful/canonically formed subclass. -/
def Entails (S : Coordinate → Prop) (j : Coordinate) : Prop :=
  ∀ (T : Task signature Bit Bit Bit) (p : Packet T), AllOf T p S → Holds T p j

def counter (j : Coordinate) : Task signature Bit Bit Bit :=
  match j with
  | .genesis => noGenesis
  | .validity => noValidity
  | .realization => noRealization
  | .application => noApplication

theorem counter_facts (j : Coordinate) :
    ¬ Holds (counter j) (packet (counter j)) j ∧
      ∀ k, k ≠ j → Holds (counter j) (packet (counter j)) k := by
  cases j <;> constructor
  · exact noGenesis_facts.1
  · intro k hk
    cases k
    · exact False.elim (hk rfl)
    · exact noGenesis_facts.2.1
    · exact noGenesis_facts.2.2.1
    · exact noGenesis_facts.2.2.2
  · exact noValidity_facts.2.1
  · intro k hk
    cases k
    · exact noValidity_facts.1
    · exact False.elim (hk rfl)
    · exact noValidity_facts.2.2.1
    · exact noValidity_facts.2.2.2
  · exact noRealization_facts.2.2.1
  · intro k hk
    cases k
    · exact noRealization_facts.1
    · exact noRealization_facts.2.1
    · exact False.elim (hk rfl)
    · exact noRealization_facts.2.2.2
  · exact noApplication_facts.2.2.2
  · intro k hk
    cases k
    · exact noApplication_facts.1
    · exact noApplication_facts.2.1
    · exact noApplication_facts.2.2.1
    · exact False.elim (hk rfl)

/-- Complete atlas for positive conjunctions: only projection implications
hold uniformly over unrestricted Tasks. Necessity is proved using four actual
countermodels. This does not assert all sixteen Boolean patterns occur. -/
theorem B2_T8_conjunctive_atlas (S : Coordinate → Prop) (j : Coordinate) :
    Entails S j ↔ S j := by
  constructor
  · intro h
    classical
    exact Classical.byContradiction fun hj => by
      apply (counter_facts j).1
      apply h (counter j) (packet (counter j))
      intro k hk
      exact (counter_facts j).2 k (fun e => hj (e ▸ hk))
  · intro hj T p h
    exact h j hj

theorem B2_T8_pairwise (i j : Coordinate) : Entails (fun k => k = i) j ↔ j = i :=
  B2_T8_conjunctive_atlas _ _

/-- Genesis need not supply an inhabitant. The empty table is reifiable. -/
def emptyPresentation : Presentation signature where
  states := 0
  system := ⟨fun _ x => Fin.elim0 x,fun _ x => Fin.elim0 x⟩

def emptyTask : Task signature (Fin 0) (Fin 0) Bit where
  presentation := emptyPresentation
  formation := ⟨fun _ _ => True,fun _ _ _ => False⟩
  allowedFormationSource := fun _ => True
  lawScope := fun _ => True
  claims := fun _ => False
  runtime := emptyPresentation.system
  invariant := fun _ => True
  encode := fun x => Fin.elim0 x
  decode := fun c => Fin.elim0 c.val
  initialSpec := none
  initialRuntime := none
  requiredPermissions := fun _ => []
  availablePermission := fun _ => False
  requiredSources := fun _ => []
  availableSource := fun _ => False
  inputScope := fun _ => True
  inputState := fun x => Fin.elim0 x
  request := fun x => Fin.elim0 x
  extract := fun i => Fin.elim0 i
  target := fun i => Fin.elim0 i

theorem empty_genesis : RawGenesis emptyTask ⟨.start source emptyPresentation⟩ := by
  simp [RawGenesis,emptyTask,ChecksFormation,FormationTrace.last]

theorem empty_other_certificates :
    ¬ RawValidity emptyTask ∧ ¬ RawRealization emptyTask ∧ ¬ RawApplication emptyTask := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨x,_⟩ := h.1
    exact Fin.elim0 x
  · intro h
    obtain ⟨x,_,_,_,_⟩ := h.1
    exact Fin.elim0 x
  · intro h
    obtain ⟨x,_⟩ := h.1
    exact Fin.elim0 x

/-- Same public specification state, distinct permitted application outputs.
The declared public observation is constant; extraction uses private state. -/
def publicSingleton : Presentation signature where
  states := 1
  system := ⟨fun _ _ => some ⟨0, by decide⟩,fun _ _ => (0 : Bit)⟩

def singletonState : Fin publicSingleton.states := ⟨0, by simp [publicSingleton]⟩

def hiddenOutput : Task signature Bit Bit Bit where
  presentation := publicSingleton
  formation := ⟨fun _ _ => True,fun _ _ _ => False⟩
  allowedFormationSource := fun _ => True
  lawScope := fun _ => True
  claims := fun p => p = .truth
  runtime := ⟨fun _ x => some x,fun _ _ => (0 : Bit)⟩
  invariant := fun _ => True
  encode := fun _ => some ⟨(0 : Bit),True.intro⟩
  decode := fun _ => singletonState
  initialSpec := some singletonState
  initialRuntime := some 0
  requiredPermissions := fun _ => []
  availablePermission := fun _ => False
  requiredSources := fun _ => []
  availableSource := fun _ => False
  inputScope := fun _ => True
  inputState := some
  request := fun _ => [command]
  extract := fun _ x => some x
  target := id

theorem hidden_output_realization : RawRealization hiddenOutput := by
  refine ⟨⟨singletonState,⟨(0 : Bit),True.intro⟩,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · simp [PermissionSourceOK,hiddenOutput]
  · intro x
    refine ⟨⟨(0 : Bit),True.intro⟩,rfl,?_⟩
    change singletonState = x
    apply Fin.ext
    change 0 = x.val
    have hx := x.isLt
    change x.val < 1 at hx
    omega
  · intro a c
    exact ⟨True.intro,rfl⟩
  · intro i c
    rfl

theorem hidden_output_application : RawApplication hiddenOutput := by
  refine ⟨⟨0,True.intro⟩,?_⟩
  intro i _
  exact ⟨i,i,rfl,True.intro,rfl,rfl⟩

theorem hidden_output_no_factor
    (out : Bit → Fin hiddenOutput.presentation.states → Option Bit) :
    ¬ OutputFactor hiddenOutput out := by
  intro h
  have h0 := h 0 ⟨0,True.intro⟩
  have h1 := h 0 ⟨1,True.intro⟩
  have contradiction : some (0 : Bit) = some (1 : Bit) := h0.trans h1.symm
  exact (by decide : (0 : Bit) ≠ 1) (Option.some.inj contradiction)

theorem hidden_output_wrong_readback :
    RawApplication hiddenOutput ∧
    ¬ SpecificationApplication hiddenOutput (fun _ _ => some (0 : Bit)) := by
  refine ⟨hidden_output_application,?_⟩
  intro h
  obtain ⟨c,q,_,_,ht⟩ := h.2 (1 : Bit) True.intro
  exact (by decide : (0 : Bit) ≠ 1) (Option.some.inj ht)

end B2.Examples.Atlas
