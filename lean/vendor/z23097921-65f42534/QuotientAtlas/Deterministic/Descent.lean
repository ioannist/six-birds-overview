import QuotientAtlas.Algebra.UnaryDynamics
import LessMore.Descent

/-!
# QuotientAtlas.Deterministic.Descent

Split-pair and commuting-square forms of exact deterministic descent.
-/

namespace QuotientAtlas.Deterministic

universe u

abbrev LawDescends := @LessMore.LawDescends
abbrev HasSplitPair := @LessMore.HasSplitPair
abbrev NoSplitPair := @LessMore.NoSplitPair
abbrev TargetReadout := @LessMore.TargetReadout
/-- Canonical self-quotient descent through a setoid class map. -/
def DescendsOnQuotient {X : Type} (R : Setoid X) (F : X → X) : Prop :=
  LessMore.LawDescends (canonicalQuotientMap R) F (canonicalQuotientMap R)

/-- Stability constructs a law on the canonical quotient. -/
theorem descendsOnQuotient_of_stable {X : Type} (R : Setoid X)
    (F : X → X) (hStable : LessMore.Dynamics.FStable F R.r) :
    DescendsOnQuotient R F := by
  rcases exactQuotientDynamics_of_stable R F hStable with ⟨Fbar, hbar⟩
  refine ⟨fun y => Fbar y.val, ?_⟩
  intro x
  exact hbar x

/-- Canonical quotient lawhood forces relation stability. -/
theorem stable_of_descendsOnQuotient {X : Type} (R : Setoid X)
    (F : X → X) : DescendsOnQuotient R F →
      LessMore.Dynamics.FStable F R.r := by
  rintro ⟨Fbar, hbar⟩ x y hxy
  apply Quotient.exact
  calc
    Quotient.mk R (F x) = Fbar (SixBirdsIII.qImage (canonicalQuotientMap R) x) :=
      (hbar x).symm
    _ = Fbar (SixBirdsIII.qImage (canonicalQuotientMap R) y) := by
      apply congrArg Fbar
      apply Subtype.ext
      exact Quotient.sound hxy
    _ = Quotient.mk R (F y) := hbar y

/-- Exact deterministic descent, stability, and absence of split pairs agree. -/
theorem deterministic_descent_normal_form {X : Type} (R : Setoid X)
    (F : X → X) :
    DescendsOnQuotient R F ↔
      LessMore.Dynamics.FStable F R.r := by
  exact ⟨stable_of_descendsOnQuotient R F,
    descendsOnQuotient_of_stable R F⟩

/-- General map/readout descent is equivalent to absence of split pairs. -/
theorem lawDescends_iff_noSplitPair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LawDescends q F r ↔ NoSplitPair q F r :=
  LessMore.lawDescends_iff_noSplitPair q F r

/-- A split pair is exactly a failed descent certificate. -/
theorem hasSplitPair_iff_not_lawDescends {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r ↔ ¬ LawDescends q F r :=
  LessMore.hasSplitPair_iff_not_lawDescends q F r

end QuotientAtlas.Deterministic
