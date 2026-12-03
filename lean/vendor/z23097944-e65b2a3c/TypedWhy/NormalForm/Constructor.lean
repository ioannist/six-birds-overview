import TypedWhy.NormalForm.ResidualBuilder
namespace TypedWhy

inductive ModalTag where | noAdmittedModels | forced | impossible | contingent
  deriving DecidableEq, Repr

def modalTag {M : Type} {S : ModelScope M} {p : M → Bool} : ModalEvidence S p → ModalTag
  | .noAdmittedModels _ => .noAdmittedModels
  | .forced _ _ => .forced
  | .impossible _ _ => .impossible
  | .contingent _ _ _ _ _ _ => .contingent

def ModalMeaning {M : Type} (S : ModelScope M) (p : M → Bool) : ModalTag → Prop
  | .noAdmittedModels => ¬ S.Inhabited
  | .forced => S.Inhabited ∧ Forced S p
  | .impossible => S.Inhabited ∧ Impossible S p
  | .contingent => Contingent S p

theorem modalEvidence_means {M : Type} {S : ModelScope M} {p : M → Bool}
    (r : ModalEvidence S p) : ModalMeaning S p (modalTag r) := by
  cases r with
  | noAdmittedModels h => rintro ⟨m,hm⟩; have := h m; simp_all
  | forced hne h => exact ⟨hne,h⟩
  | impossible hne h => exact ⟨hne,h⟩
  | contingent a b ha hb pa pb => exact ⟨a,b,ha,hb,pa,pb⟩

def factorFlag {X B Y : Type} {q : X → B} {h : X → Y} : FactorResult q h → Bool
  | .factor _ _ => true | .split _ => false

theorem factorFlag_exact {X B Y : Type} {q : X → B} {h : X → Y}
    (r : FactorResult q h) : factorFlag r = true ↔ Factors q h := by
  cases r with
  | factor f hf => exact ⟨fun _ => ⟨f,hf⟩,fun _ => rfl⟩
  | split w => exact ⟨(by intro h; cases h),fun h => False.elim (split_excludes_factor w h)⟩

inductive AcquisitionTag where | unavailable | free | necessary
  deriving DecidableEq, Repr

def acquisitionTag {S : Type} {G : RouteGraph S} {s : S} {goal : S → Bool} :
    AcquisitionResult G s goal → AcquisitionTag
  | .unavailable _ _ => .unavailable
  | .free _ _ _ _ => .free
  | .necessary _ _ _ _ _ _ => .necessary

def AcquisitionMeaning {S : Type} (G : RouteGraph S) (s : S) (goal : S → Bool) : AcquisitionTag → Prop
  | .unavailable => ¬ ReachableGoal G s (fun t => goal t = true)
  | .free => FreeReachableGoal G s (fun t => goal t = true)
  | .necessary => NecessaryAcquisition G s (fun t => goal t = true)

theorem acquisitionEvidence_means {S : Type} {G : RouteGraph S} {s : S} {goal : S → Bool}
    (r : AcquisitionResult G s goal) : AcquisitionMeaning G s goal (acquisitionTag r) := by
  cases r with
  | unavailable C h =>
    rintro ⟨t,ht,⟨p⟩⟩
    have hc := (C.exact t).mpr ⟨p,p.all_permitted⟩
    have := h t hc; simp_all
  | free t ht p hp => exact ⟨t,ht,p,hp⟩
  | necessary t ht p ex no h => exact h

structure WhyDiagnostics {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) where
  modal : ModalEvidence T.models T.truth
  sourceFactor : FactorResult T.maskedBase T.maskedExplanation
  targetFactor : FactorResult T.maskedExplanation T.maskedTarget
  directFactor : FactorResult T.maskedBase T.maskedTarget
  acquisition : AcquisitionResult T.graph T.start T.goal
  evidence : EvidenceKind → Bool
  evidenceExact : ∀ k, evidence k = true ↔ EvidenceSupplied T p k
  residual : (slot : WhySlot) → BuiltResidual T p slot

/-- All substantive diagnostics are constructed by preceding algorithms. -/
def computeWhyDiagnostics {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (valid : RawValid T p) : WhyDiagnostics T p where
  modal := classifyModal T.models T.truth
  sourceFactor := findFactor (finCarrier m) T.maskedBase T.maskedExplanation
  targetFactor := findFactor (finCarrier m) T.maskedExplanation T.maskedTarget
  directFactor := findFactor (finCarrier m) T.maskedBase T.maskedTarget
  acquisition := decideAcquisition T.graph T.finiteGraph T.start T.goal
  evidence := fun k => decide (EvidenceSupplied T p k)
  evidenceExact := fun k => by simp
  residual := buildResidual T p valid

structure WhyReceipt {n m s o : Nat} (T : RawTask n m s o) where
  raw : RawPacket T
  valid : RawValid T raw
  diagnostics : WhyDiagnostics T raw
  computed : diagnostics = computeWhyDiagnostics T raw valid

def makeWhyReceipt {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (valid : RawValid T p) : WhyReceipt T :=
  ⟨p,valid,computeWhyDiagnostics T p valid,rfl⟩

/-- Actual validator followed by actual finite classifiers. No why label is
read from raw data. Invalid input is returned with its refuted predicate. -/
def normalizeWhy {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    Except (BoundRejection T) (WhyReceipt T) :=
  if h : RawValid T p then .ok (makeWhyReceipt T p h) else .error ⟨p,h⟩

theorem normalizeWhy_of_valid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T)
    (h : RawValid T p) : normalizeWhy T p = .ok (makeWhyReceipt T p h) := by
  simp [normalizeWhy,h]

theorem TW_T5_constructor {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) :
    (∃ r, normalizeWhy T p = .ok r) ↔ RawValid T p := by
  unfold normalizeWhy
  by_cases h : RawValid T p <;> simp [h]

def forgetRaw {n m s o : Nat} {T : RawTask n m s o} (r : WhyReceipt T) : RawPacket T := r.raw

def MeetsGrade {n m s o : Nat} {T : RawTask n m s o} (r : WhyReceipt T) : Prop :=
  ∀ slot, slot ∈ formObligations T.grade → slotRequired T.grade slot = true →
    (r.diagnostics.residual slot).status.discharged = true

def meetsGradeBool {n m s o : Nat} {T : RawTask n m s o} (r : WhyReceipt T) : Bool :=
  listAll (formObligations T.grade) (fun slot =>
    !slotRequired T.grade slot || (r.diagnostics.residual slot).status.discharged)

theorem meetsGradeBool_exact {n m s o : Nat} {T : RawTask n m s o} (r : WhyReceipt T) :
    meetsGradeBool r = true ↔ MeetsGrade r := by
  simp only [meetsGradeBool, listAll_spec, MeetsGrade]
  constructor
  · intro h s hs hr
    have := h s hs; simpa [hr] using this
  · intro h s hs
    cases hr : slotRequired T.grade s with
    | false => simp [hr]
    | true => simp [hr,h s hs hr]

end TypedWhy
