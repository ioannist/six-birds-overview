import TypedWhy.Factorization
namespace TypedWhy
universe u v w z

structure ExplanatoryFactors {H : Type u} {B : Type v} {E : Type w} {T : Type z}
    (b : H → B) (e : H → E) (t : H → T) where
  sourceFactor : Reached b → E
  targetFactor : Reached e → T
  sourceEquation : ∀ h, sourceFactor (toReached b h) = e h
  targetEquation : ∀ h, targetFactor (toReached e h) = t h

/-- Both obstructions are classified even when the first already fails. -/
def checkExplanation {H : Type u} {B : Type v} {E : Type w} {T : Type z}
    [DecidableEq B] [DecidableEq E] [DecidableEq T]
    (F : FiniteCarrier H) (b : H → B) (e : H → E) (t : H → T) :
    FactorResult b e × FactorResult e t := (findFactor F b e,findFactor F e t)

theorem TW_T2_obstructions {H : Type u} {B : Type v} {E : Type w} {T : Type z}
    [DecidableEq B] [DecidableEq E] [DecidableEq T]
    (F : FiniteCarrier H) (b : H → B) (e : H → E) (t : H → T) :
    (¬ Nonempty (SplitPair b e) ∧ ¬ Nonempty (SplitPair e t)) ↔
    Nonempty (ExplanatoryFactors b e t) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (TW_T2_factor F b e).2.mpr h.1
    obtain ⟨c,hc⟩ := (TW_T2_factor F e t).2.mpr h.2
    exact ⟨⟨a,c,ha,hc⟩⟩
  · rintro ⟨r⟩
    exact ⟨(TW_T2_factor F b e).2.mp ⟨r.sourceFactor,r.sourceEquation⟩,
      (TW_T2_factor F e t).2.mp ⟨r.targetFactor,r.targetEquation⟩⟩

/-- The source factor lands in the REACHED middle; no ambient label is invented. -/
def explanatoryMiddle {H : Type u} {B : Type v} {E : Type w} {T : Type z}
    {b : H → B} {e : H → E} {t : H → T}
    (r : ExplanatoryFactors b e t) (y : Reached b) : Reached e := by
  refine ⟨r.sourceFactor y, ?_⟩
  obtain ⟨h,hh⟩ := y.property
  have hy : toReached b h = y := Subtype.ext hh
  exact ⟨h,by simpa [hy] using (r.sourceEquation h).symm⟩

def explanationComposite {H : Type u} {B : Type v} {E : Type w} {T : Type z}
    {b : H → B} {e : H → E} {t : H → T}
    (r : ExplanatoryFactors b e t) : Reached b → T :=
  fun y => r.targetFactor (explanatoryMiddle r y)

theorem explanationComposite_correct {H : Type u} {B : Type v} {E : Type w} {T : Type z}
    {b : H → B} {e : H → E} {t : H → T}
    (r : ExplanatoryFactors b e t) (h : H) :
    explanationComposite r (toReached b h) = t h := by
  have hm : explanatoryMiddle r (toReached b h) = toReached e h :=
    Subtype.ext (r.sourceEquation h)
  simp only [explanationComposite,hm,r.targetEquation]
end TypedWhy
