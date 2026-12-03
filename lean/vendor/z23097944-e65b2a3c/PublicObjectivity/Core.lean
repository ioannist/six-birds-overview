import PublicObjectivity.Imports
import Mathlib.Tactic
import Mathlib.Data.ENat.Basic

namespace PublicObjectivity

universe u v w x

/-- D4-D2: a finite public record has explicitly typed fields. -/
structure PublicRecord where
  count : ℕ
  fieldType : Fin count → Type

/-- D4-D1 and D4-D2: a declared test occurrence has an instrument/intervention
kind, a raw report, a declared measurand, a supplied decoder, and a separate
report-only public bridge agreeing with that decoder on reached reports. The
field type is identified with the measurand type by construction. -/
structure LawfulTests (W : Type u) (I : Type v) (U : I → Type w)
    (Test : Type x) where
  finiteWorlds : Finite W
  inhabitedWorlds : Nonempty W
  finiteInterventions : ∀ i, Finite (U i)
  kind : Test → Σ i : I, U i
  Report : Test → Type
  Value : Test → Type
  raw : (t : Test) → W → Report t
  measurand : (t : Test) → W → Value t
  decode : (t : Test) → Report t → Value t
  calibrated : ∀ t w, decode t (raw t w) = measurand t w
  record : PublicRecord
  field : Test → Fin record.count
  fieldIdentification : ∀ t, record.fieldType (field t) = Value t
  bridge : (t : Test) → Report t → record.fieldType (field t)
  export_agrees : ∀ t w,
    Eq.mp (fieldIdentification t) (bridge t (raw t w)) = decode t (raw t w)

/-- D4-D2: every recorded public field equals the calibrated measurand on
each admitted world. -/
theorem LawfulTests.recorded_eq_measurand {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} (D : LawfulTests W I U Test)
    (t : Test) (a : W) :
    Eq.mp (D.fieldIdentification t) (D.bridge t (D.raw t a)) =
      D.measurand t a := by
  rw [D.export_agrees, D.calibrated]

/-- D4-D2: only lawfully exported tests can enter a public test set. -/
structure PublicTestSet {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test]
    (D : LawfulTests W I U Test) where
  tests : Finset Test

/-- D4-D1: at a fixed stage the declared instrument type is finite; the
test set itself remains a finite set of distinct occurrence identities. -/
structure FixedStage {W : Type u} {I : Type v} [Fintype I]
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    (D : LawfulTests W I U Test) where
  publicTests : PublicTestSet D

/-- D4-D2: the pooled calibrated readout, indexed by admitted occurrences. -/
def pooled {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (w : W) : (t : ↑F.tests) → D.Value t.1 :=
  fun t => D.measurand t.1 w

/-- D4-D2: public kernel of the calibrated pooled readout. -/
def publicKernel {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (a b : W) : Prop :=
  ∀ t ∈ F.tests, D.measurand t a = D.measurand t b

/-- D4-D2: target identifiability is kernel inclusion. -/
def Identifiable {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) {T : Type*} (p : W → T) : Prop :=
  ∀ a b, publicKernel F a b → p a = p b

/-- D4-D3: test occurrences separating two admitted worlds. -/
noncomputable def TSep {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (a b : W) : Finset Test := by
  classical
  exact F.tests.filter (fun t => D.measurand t a ≠ D.measurand t b)

/-- D4-D3: the image of test separators under a declared group assignment. -/
noncomputable def GSep {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    (a b : W) : Finset G := (TSep F a b).image group

/-- D4-D3: prospectively declared common-mode failure scopes. -/
structure FailureScope (G : Type*) [DecidableEq G] where
  allowed : Finset G → Prop

/-- D4-D4: historical source independence is separate from separation and
from any probability law. -/
structure SourceIndependence (I : Type*) where
  independentRoots : I → I → Prop

/-- D4-D4: statistical independence requires a supplied joint law; it is not
inferred from the source or separator predicates. -/
structure StatisticalIndependence (Ω I : Type*) where
  jointLaw : Ω → ℚ≥0
  independent : I → I → Prop

/-- D4-D5: a known erasure removes all coordinates in a declared scope. -/
structure Erasure {G : Type*} [DecidableEq G] (scope : FailureScope G) where
  failed : Finset G
  allowed : scope.allowed failed

/-- D4-D5: the decoder sees `none` exactly at known erased groups. -/
def Erasure.report {G : Type*} [DecidableEq G] {scope : FailureScope G}
    (E : Erasure scope) {Code : G → Type*}
    (original : (g : G) → Code g) (g : G) : Option (Code g) :=
  if g ∈ E.failed then none else some (original g)

/-- D4-D5: an unknown corruption changes values only in a bounded group set. -/
def Corruption {G : Type*} [DecidableEq G] (b : ℕ)
    {Code : G → Type*} (original report : (g : G) → Code g) : Prop :=
  ∃ failed : Finset G, failed.card ≤ b ∧ ∀ g ∉ failed, report g = original g

/-- D4-D6: the dependent transcript of one source group. -/
def Transcript {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    (γ : G) : Type x :=
  (t : {t : Test // t ∈ F.tests ∧ group t = γ}) → D.Value t.1

/-- D4-D6: the codeword has one dependent transcript per group. -/
def codeword {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    (a : W) : (γ : G) → Transcript F group γ :=
  fun _ t => D.measurand t.1 a

/-- D4-D6: Hamming distance counts differing group coordinates. -/
noncomputable def groupDistance {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) : ℕ := by
  classical
  exact hammingDist (codeword F group a) (codeword F group b)

/-- D4-D6: target distance in `ℕ∞`; an empty set of target-different pairs
has infimum `⊤`. -/
noncomputable def targetDistance {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type*} (p : W → T) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ a b : W, p a ≠ p b ∧ d = groupDistance F group a b }

/-- D4-D6: the target distance of a constant target is `⊤`. -/
theorem targetDistance_constant_top {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type*} (p : W → T)
    (h : ∀ a b, p a = p b) : targetDistance F group p = ⊤ := by
  have hempty : {d : ℕ∞ | ∃ a b : W, p a ≠ p b ∧
      d = groupDistance F group a b} = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro a b hab
    exact (hab.1 (h a b)).elim
  change sInf {d : ℕ∞ | ∃ a b : W, p a ≠ p b ∧
    d = groupDistance F group a b} = ⊤
  rw [hempty]
  simp

end PublicObjectivity
