import LeverageLayers.Imports
namespace LeverageLayers
universe u v w p
/-- L1-D5. Proof theories are opaque data; no proof-obstruction predicate is asserted. -/
structure Interface (Z : Type u) (O : Type v) (V : Type w) (Theory : Type := Unit) where
  q : Z → O
  L : Type p
  ev : L → O → V
  cost : L → ℕ
  B : Option ℕ
  T : Option Theory := none

def Interface.Adm {Z O V Theory} (I : Interface Z O V Theory) (p : I.L) : Prop :=
  match I.B with
  | none => True
  | some b => I.cost p ≤ b

def Interface.Avail {Z O V Theory} (I : Interface Z O V Theory) (s : Z → V) : Prop :=
  ∃ p : I.L, I.Adm p ∧ ∀ z, I.ev p (I.q z) = s z

/-- L1-D6.1 (image-relative, independent of codomain inhabitation). -/
def InformationObstruction {Z O V : Type} (q : Z → O) (s : Z → V) : Prop :=
  ∃ z z', q z = q z' ∧ s z ≠ s z'

def ConstructionObstruction {Z O V Theory : Type} (I : Interface Z O V Theory) (s : Z → V) : Prop :=
  ¬InformationObstruction I.q s ∧ ¬I.Avail s

/-- L1-D7. -/
def StrictGain {Z O O' V Theory Theory' : Type} (I : Interface Z O V Theory) (I' : Interface Z O' V Theory')
    (s : Z → V) : Prop := ¬I.Avail s ∧ I'.Avail s

theorem information_iff_not_factors {Z O V : Type} (q : Z → O) (s : Z → V) :
    InformationObstruction q s ↔ ¬LessMore.FactorsThrough q s := by
  classical
  rw [← LessMore.fiberConstant_iff_factorsThrough]
  simp [InformationObstruction, LessMore.FiberConstant]

theorem information_iff_not_total {Z O V : Type} [Nonempty V]
    (q : Z → O) (s : Z → V) :
    InformationObstruction q s ↔ ¬∃ f : O → V, ∀ z, s z = f (q z) := by
  rw [information_iff_not_factors, factorsThrough_iff_total]

theorem injective_no_information {Z O V : Type} (q : Z → O)
    (hq : Function.Injective q) (s : Z → V) : ¬InformationObstruction q s := by
  rintro ⟨z, z', hq', hs⟩
  exact hs (congrArg s (hq hq'))

theorem no_gain_self {Z O V Theory : Type} (I : Interface Z O V Theory) (s : Z → V) :
    ¬StrictGain I I s := fun h => h.1 h.2
/-- The original Unit-theory predicates are retained as specializations. -/
theorem constructionObstruction_unit_iff {Z O V : Type} (I : Interface Z O V)
    (s : Z → V) : ConstructionObstruction I s ↔
    ¬InformationObstruction I.q s ∧ ¬I.Avail s := Iff.rfl

theorem strictGain_unit_iff {Z O O' V : Type} (I : Interface Z O V)
    (I' : Interface Z O' V) (s : Z → V) :
    StrictGain I I' s ↔ ¬I.Avail s ∧ I'.Avail s := Iff.rfl

theorem no_gain_self_unit {Z O V : Type} (I : Interface Z O V) (s : Z → V) :
    ¬StrictGain I I s := no_gain_self I s
end LeverageLayers
