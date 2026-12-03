import TypedWhy.NormalForm.Decisions
namespace TypedWhy

def slotMeaning {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : WhySlot → ResidualMeaning
  | .sourceFactor =>
    ⟨SlotSupported T p .sourceFactor, SplitPair T.maskedBase T.maskedExplanation,
      (fun w => split_excludes_factor w),0,0,none⟩
  | .targetFactor =>
    ⟨SlotSupported T p .targetFactor, SplitPair T.maskedExplanation T.maskedTarget,
      (fun w => split_excludes_factor w),0,0,none⟩
  | slot =>
    ⟨SlotSupported T p slot,Empty,(fun e => nomatch e),measuredTime p,T.grade.budget.getD 0,none⟩

structure BuiltResidual {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) (slot : WhySlot) where
  status : ResidualEvidence (slotMeaning T p slot)
  exact : status.discharged = true ↔ SlotSupported T p slot

/-- The numeric case contains the independently checked inequality. -/
def positiveResidual {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (slot : WhySlot) (h : SlotSupported T p slot) : BuiltResidual T p slot := by
  cases slot with
  | budget =>
    cases hb : T.grade.budget with
    | none => simp [SlotSupported,BudgetSupported,hb] at h
    | some b =>
      have hp : submittedTimes p ≠ [] ∧ measuredTime p ≤ b := by
        simpa [SlotSupported,BudgetSupported,hb] using h
      have eq : (slotMeaning T p .budget).predicate ↔
          (slotMeaning T p .budget).quantity ≤ (slotMeaning T p .budget).bound := by
        simp [slotMeaning,SlotSupported,BudgetSupported,hb,hp.1]
      exact ⟨.bounded eq (by simpa [slotMeaning,hb] using hp.2),⟨fun _ => h,fun _ => rfl⟩⟩
  | scope => exact ⟨.resolved h,⟨fun _ => h,fun _ => rfl⟩⟩
  | nonempty => exact ⟨.resolved h,⟨fun _ => h,fun _ => rfl⟩⟩
  | sourceFactor => exact ⟨.resolved h,⟨fun _ => h,fun _ => rfl⟩⟩
  | targetFactor => exact ⟨.resolved h,⟨fun _ => h,fun _ => rfl⟩⟩
  | targetReach => exact ⟨.resolved h,⟨fun _ => h,fun _ => rfl⟩⟩
  | evidence k => exact ⟨.resolved h,⟨fun _ => h,fun _ => rfl⟩⟩

/-- Missing proof/run tokens yield unchecked, NOT a theorem of nonexistence.
Only an actual failed semantic gate yields blocked; factor failures retain
actual split pairs. -/
def negativeResidual {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (slot : WhySlot) (h : ¬ SlotSupported T p slot) : BuiltResidual T p slot := by
  have no : False ↔ SlotSupported T p slot := ⟨False.elim,h⟩
  cases slot with
  | sourceFactor =>
    cases findFactor (finCarrier m) T.maskedBase T.maskedExplanation with
    | factor f hf => exact False.elim (h ⟨f,hf⟩)
    | split w => exact ⟨.exposedModulus w,by simpa [ResidualEvidence.discharged] using no⟩
  | targetFactor =>
    cases findFactor (finCarrier m) T.maskedExplanation T.maskedTarget with
    | factor f hf => exact False.elim (h ⟨f,hf⟩)
    | split w => exact ⟨.exposedModulus w,by simpa [ResidualEvidence.discharged] using no⟩
  | evidence k =>
    cases k with
    | interpretedBridge => exact ⟨.requiresBridge T.environment.programSource,by simpa [ResidualEvidence.discharged] using no⟩
    | publicCredit => exact ⟨.requiresBridge T.environment.programSource,by simpa [ResidualEvidence.discharged] using no⟩
    | modalClassification => exact ⟨.blocked h,by simpa [ResidualEvidence.discharged] using no⟩
    | pointOutput => exact ⟨.unchecked,by simpa [ResidualEvidence.discharged] using no⟩
    | programAgreement => exact ⟨.unchecked,by simpa [ResidualEvidence.discharged] using no⟩
    | derivation => exact ⟨.unchecked,by simpa [ResidualEvidence.discharged] using no⟩
    | modelCoverage => exact ⟨.unchecked,by simpa [ResidualEvidence.discharged] using no⟩
    | occurrence => exact ⟨.unchecked,by simpa [ResidualEvidence.discharged] using no⟩
  | budget =>
    if empty : submittedTimes p = [] then
      exact ⟨.unchecked,by simpa [ResidualEvidence.discharged] using no⟩
    else exact ⟨.blocked h,by simpa [ResidualEvidence.discharged] using no⟩
  | scope => exact ⟨.blocked h,by simpa [ResidualEvidence.discharged] using no⟩
  | nonempty => exact ⟨.blocked h,by simpa [ResidualEvidence.discharged] using no⟩
  | targetReach => exact ⟨.blocked h,by simpa [ResidualEvidence.discharged] using no⟩

def buildResidual {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (valid : RawValid T p) (slot : WhySlot) : BuiltResidual T p slot := by
  match searchList (fun e : ScopeExclusion => e.slot = slot) p.exclusions with
  | .found e he hs =>
    have ex := valid.2.2.2.2.2.2
    obtain ⟨_,_,_,hn⟩ := ex.2 e he
    have hnot : ¬ SlotSupported T p slot := by simpa [hs] using hn
    exact ⟨.outsideScope e,⟨(by intro h; cases h),fun h => False.elim (hnot h)⟩⟩
  | .absent _ =>
    if h : SlotSupported T p slot then exact positiveResidual T p slot h
    else exact negativeResidual T p slot h

/-- Constructed total assignment; a caller cannot omit a formed obligation. -/
def constructedResidualAssignment {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (valid : RawValid T p) : TotalResidualAssignment T.grade (slotMeaning T p) :=
  ⟨fun slot _ => (buildResidual T p valid slot).status⟩

end TypedWhy
