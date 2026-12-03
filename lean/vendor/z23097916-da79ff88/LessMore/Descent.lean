import LessMore.Factorization

/-!
# LessMore.Descent

Lawhood through a finite interface.  The map `F` and target readout `r` enter
only through the composite `x ↦ r (F x)`.  The lower law lives on the reachable
image of the source lens, so no surjectivity hypothesis is required.
-/

namespace LessMore

/-- The extensional target readout whose descent is being tested. -/
def TargetReadout {X Y R : Type} (F : X → Y) (r : Y → R) : X → R :=
  fun x => r (F x)

/-- A law is available at the `q`-layer when its target readout factors through
the reachable image of `q`. -/
def LawDescends {X Q Y R : Type} (q : X → Q) (F : X → Y) (r : Y → R) : Prop :=
  FactorsThrough q (TargetReadout F r)

/-- Pointwise split-pair obstruction. -/
def SplitPairObstruction {X Q Y R : Type} (q : X → Q) (F : X → Y)
    (r : Y → R) : (X × X) → Prop :=
  fun pair => q pair.1 = q pair.2 ∧ r (F pair.1) ≠ r (F pair.2)

/-- Predicate-level emptiness of an obstruction family. -/
def ObstructionEmpty {A : Type} (obstruction : A → Prop) : Prop :=
  ∀ a, ¬ obstruction a

/-- Existential form of the split-pair obstruction. -/
def HasSplitPair {X Q Y R : Type} (q : X → Q) (F : X → Y)
    (r : Y → R) : Prop :=
  ∃ x x' : X, q x = q x' ∧ r (F x) ≠ r (F x')

/-- Fiberwise form of obstruction emptiness. -/
def NoSplitPair {X Q Y R : Type} (q : X → Q) (F : X → Y)
    (r : Y → R) : Prop :=
  ∀ x x' : X, q x = q x' → r (F x) = r (F x')

/-- The fiberwise and pair-predicate presentations of emptiness agree. -/
theorem noSplitPair_iff_obstructionEmpty {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    NoSplitPair q F r ↔ ObstructionEmpty (SplitPairObstruction q F r) := by
  constructor
  · intro h pair hpair
    rcases pair with ⟨x, x'⟩
    exact hpair.2 (h x x' hpair.1)
  · intro h x x' hq
    exact Classical.byContradiction (fun hneq =>
      False.elim (h (x, x') ⟨hq, hneq⟩))

/-- Having a split pair is exactly failure of the fiberwise condition. -/
theorem hasSplitPair_iff_not_noSplitPair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r ↔ ¬ NoSplitPair q F r := by
  classical
  constructor
  · rintro ⟨x, x', hq, hneq⟩ hno
    exact hneq (hno x x' hq)
  · intro hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    intro x x' hq
    apply Classical.byContradiction
    intro hneq
    exact hnone ⟨x, x', hq, hneq⟩

/-- LDML-T3: lawhood is exactly absence of a split pair. -/
theorem lawDescends_iff_noSplitPair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LawDescends q F r ↔ NoSplitPair q F r := by
  constructor
  · intro hdesc
    exact factorsThrough_implies_fiberConstant q (TargetReadout F r) hdesc
  · intro hno
    exact fiberConstant_implies_factorsThrough q (TargetReadout F r) hno

/-- Obstruction-predicate normal form of LDML-T3. -/
theorem descent_iff_no_split_pair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LawDescends q F r ↔
      ObstructionEmpty (SplitPairObstruction q F r) := by
  exact (lawDescends_iff_noSplitPair q F r).trans
    (noSplitPair_iff_obstructionEmpty q F r)

/-- Any exhibited split pair refutes lawhood at the declared interface. -/
theorem not_lawDescends_of_hasSplitPair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r → ¬ LawDescends q F r := by
  intro hsplit hdesc
  have hno : NoSplitPair q F r :=
    (lawDescends_iff_noSplitPair q F r).1 hdesc
  exact (hasSplitPair_iff_not_noSplitPair q F r).1 hsplit hno

/-- Positive obstruction normal form: a split pair exists exactly when the law
fails to descend. -/
theorem hasSplitPair_iff_not_lawDescends {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r ↔ ¬ LawDescends q F r := by
  classical
  constructor
  · exact not_lawDescends_of_hasSplitPair q F r
  · intro hnot
    apply Classical.byContradiction
    intro hnoSplit
    apply hnot
    apply (lawDescends_iff_noSplitPair q F r).2
    intro x x' hq
    apply Classical.byContradiction
    intro hneq
    exact hnoSplit ⟨x, x', hq, hneq⟩

/-- The descended law is unique on the reachable source image. -/
theorem descended_law_unique_on_image {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R)
    (lower lower' : SixBirdsIII.ImageOf q → R)
    (hlower : ∀ x : X, lower (SixBirdsIII.qImage q x) = r (F x))
    (hlower' : ∀ x : X, lower' (SixBirdsIII.qImage q x) = r (F x)) :
    lower = lower' := by
  exact factor_unique_on_image q (TargetReadout F r) lower lower' hlower hlower'

end LessMore
