import PublicObjectivity.Core

namespace PublicObjectivity

universe u v w x

/-- D4-D7: an increasing schedule of finite, lawful public test sets. -/
structure TestSchedule {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] (D : LawfulTests W I U Test) where
  stage : ℕ → PublicTestSet D
  increasing : ∀ n, (stage n).tests ⊆ (stage (n + 1)).tests

/-- D4-D8: a public transport is a bijection of reached pooled images that
commutes with the two readouts. Receipts are separate data. -/
structure PublicTransport {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F G : PublicTestSet D) where
  map : _root_.Equiv {v // v ∈ Set.range (pooled F)}
    {v // v ∈ Set.range (pooled G)}
  commutes : ∀ w, map ⟨pooled F w, ⟨w, rfl⟩⟩ =
    ⟨pooled G w, ⟨w, rfl⟩⟩

/-- D4-D9: a decision has a fixed target, finite read set, and decoding rule. -/
structure Decision (W : Type u) (Test : Type x) [DecidableEq Test]
    (Value : Test → Type) where
  Target : Type
  target : W → Target
  read : Finset Test
  rule : ((t : ↑read) → Value t.1) → Target

/-- D4-D9: verification quantifies over every admitted world. -/
def Verified {W : Type u} {Test : Type x} [DecidableEq Test]
    {Value : Test → Type} (measurand : (t : Test) → W → Value t)
    (d : Decision W Test Value) : Prop :=
  ∀ w, d.rule (fun t => measurand t.1 w) = d.target w

/-- D4-D9: a finite execution record logs each executed test's reading. -/
structure ExecutionRecord (W : Type u) (Test : Type x) [DecidableEq Test]
    (Value : Test → Type) (measurand : (t : Test) → W → Value t) where
  actualWorld : W
  executed : Finset Test
  reading : (t : ↑executed) → Value t.1
  faithful : ∀ t, reading t = measurand t.1 actualWorld

/-- D4-D9: coverage demands that each decision reads only executed tests. -/
def Covered {W : Type u} {Test : Type x} [DecidableEq Test]
    {Value : Test → Type} {measurand : (t : Test) → W → Value t}
    (panel : List (Decision W Test Value))
    (record : ExecutionRecord W Test Value measurand) : Prop :=
  ∀ d ∈ panel, d.read ⊆ record.executed

/-- D4-D9: operational sufficiency is verification plus executed coverage. -/
def OperationallySufficient {W : Type u} {Test : Type x}
    [DecidableEq Test] {Value : Test → Type}
    (measurand : (t : Test) → W → Value t)
    (panel : List (Decision W Test Value))
    (record : ExecutionRecord W Test Value measurand) : Prop :=
  (∀ d ∈ panel, Verified measurand d) ∧ Covered panel record

/-- D4-D10: a certificate lists required test occurrences and adapters. -/
structure Certificate (Test Adapter : Type*) [DecidableEq Test]
    [DecidableEq Adapter] where
  tests : Finset Test
  adapters : Finset Adapter

/-- D4-D10: per-item nonnegative rational costs. -/
structure CostModel (Test Adapter : Type*) where
  testCost : Test → ℚ≥0
  adapterCost : Adapter → ℚ≥0
  reverificationUnit : ℚ≥0

/-- D4-D10: one certificate pays each item once. -/
def certificateCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (c : Certificate Test Adapter) : ℚ≥0 :=
  (∑ t ∈ c.tests, C.testCost t) + (∑ a ∈ c.adapters, C.adapterCost a)

/-- D4-D10: a family pays the union of its test and adapter items once. -/
def sharedCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (cs : List (Certificate Test Adapter)) : ℚ≥0 :=
  (∑ t ∈ cs.foldl (fun s c => s ∪ c.tests) ∅, C.testCost t) +
    ∑ a ∈ cs.foldl (fun s c => s ∪ c.adapters) ∅, C.adapterCost a

/-- D4-D10: the individual cost counts each certificate separately. -/
def individualCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (cs : List (Certificate Test Adapter)) : ℚ≥0 :=
  (cs.map (certificateCost C)).sum

/-- D4-D10: transport pays for its declared adapters. -/
def transportCost {Test Adapter : Type*} [DecidableEq Adapter]
    (C : CostModel Test Adapter) (adapters : Finset Adapter) : ℚ≥0 :=
  ∑ a ∈ adapters, C.adapterCost a

/-- D4-D10: withdrawal causes one re-verification charge per certificate
containing the withdrawn occurrence. -/
noncomputable def withdrawalCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (cs : List (Certificate Test Adapter)) (t : Test) : ℚ≥0 := by
  classical
  exact (cs.filter (fun c => t ∈ c.tests)).length * C.reverificationUnit

/-- D4-D10: a budget schedule and its inclusive cumulative budget. -/
structure BudgetSchedule where
  increment : ℕ → ℚ≥0

def BudgetSchedule.cumulative (B : BudgetSchedule) (n : ℕ) : ℚ≥0 :=
  ∑ k ∈ Finset.range (n + 1), B.increment k

/-- D4-D11: a growing system keeps one world and one occurrence universe.
Every stage has finite active instruments and execution records. -/
structure GrowingSystem (W : Type u) (I : Type v) (U : I → Type w)
    (Test : Type x) [DecidableEq I] [DecidableEq Test]
    (D : LawfulTests W I U Test) (Adapter : Type*)
    [DecidableEq Adapter] where
  decision : ℕ → Decision W Test D.Value
  decision_verified : ∀ n, Verified D.measurand (decision n)
  active : ℕ → Finset I
  execution : ℕ → ExecutionRecord W Test D.Value D.measurand
  stageAdapters : ℕ → Finset Adapter
  active_mono : ∀ n, active n ⊆ active (n + 1)
  execution_mono : ∀ n, (execution n).executed ⊆ (execution (n + 1)).executed
  active_of_read : ∀ n t, t ∈ (decision n).read → (D.kind t).1 ∈ active n
  covered : ∀ n k, 1 ≤ k → k ≤ n → (decision k).read ⊆ (execution n).executed
  permittedRead : ℕ → Finset Test → Prop
  currentPermitted : ∀ n, permittedRead n (decision n).read
  pairAdapter : Finset I → Adapter
  pairAdapter_injective : Function.Injective pairAdapter

/-- D4-D10/D4-D11: the stage certificate has exactly the decision's read set
and its declared stage adapters. -/
def GrowingSystem.stageCertificate {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) :
    Certificate Test Adapter :=
  ⟨(S.decision n).read, S.stageAdapters n⟩

/-- D4-D10/D4-D11: cumulative acquired tests are the union of read sets. -/
def GrowingSystem.acquired {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Finset Test :=
  (Finset.Icc 1 n).biUnion (fun k => (S.decision k).read)

/-- D4-D10: cumulative acquired adapters are the union of the stage
certificates' adapters. Each adapter is retained and paid only once. -/
def GrowingSystem.cumulativeAdapters {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Finset Adapter :=
  (Finset.Icc 1 n).biUnion S.stageAdapters

/-- D4-D10: the cumulative ledger pays each acquired test and adapter once. -/
def GrowingSystem.requiredCost {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (C : CostModel Test Adapter)
    (n : ℕ) : ℚ≥0 :=
  (∑ t ∈ S.acquired n, C.testCost t) +
    ∑ a ∈ S.cumulativeAdapters n, C.adapterCost a

/-- D4-D11: a necessary fresh occurrence is in this read set, outside the
cumulative previous acquisition, and absent from no permitted verified rule. -/
def GrowingSystem.FreshForcing {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ t ∈ (S.decision n).read, t ∉ S.acquired (n - 1) ∧
    ∀ (R : Finset Test) (rule : ((s : ↑R) → D.Value s.1) → (S.decision n).Target),
      S.permittedRead n R → t ∉ R →
      ¬ ∀ w, rule (fun s => D.measurand s.1 w) = (S.decision n).target w

/-- D4-D11: pairwise validation requires an adapter for every unordered
active pair and at least `n` active instruments. -/
def GrowingSystem.PairwiseForcing {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Prop :=
  n ≤ (S.active n).card ∧
    ∀ i ∈ S.active n, ∀ j ∈ S.active n, i ≠ j →
      S.pairAdapter {i,j} ∈ S.stageAdapters n

end PublicObjectivity
