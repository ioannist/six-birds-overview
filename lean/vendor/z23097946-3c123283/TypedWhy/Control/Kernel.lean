import TypedWhy.Viability
import TypedWhy.FiniteSearch
namespace TypedWhy
universe u v

def controlGood {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (K : S → Bool) (s : S) (a : A) : Bool :=
  C.enabled s a && (allowed s a && (decide (C.successors s a ≠ []) &&
    listAll (C.successors s a) K))

theorem controlGood_spec {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (K : S → Bool) (s : S) (a : A) :
    controlGood C allowed K s a = true ↔
    C.enabled s a = true ∧ allowed s a = true ∧ C.successors s a ≠ [] ∧
      ∀ t, t ∈ C.successors s a → K t = true := by
  simp only [controlGood, Bool.and_eq_true, decide_eq_true_eq, listAll_spec]

def controlPreBool {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (K : S → Bool) (s : S) : Bool :=
  C.safe s && C.actions.elements.any (controlGood C allowed K s)

theorem controlPre_spec {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (K : S → Bool) (s : S) :
    controlPreBool C allowed K s = true ↔ C.Pre allowed (fun t => K t = true) s := by
  simp only [controlPreBool, Bool.and_eq_true, List.any_eq_true, ControlModel.Pre]
  constructor
  · rintro ⟨hs,a,_,ha⟩
    exact ⟨hs,a,(controlGood_spec C allowed K s a).mp ha⟩
  · rintro ⟨hs,a,ha⟩
    exact ⟨hs,a,C.actions.mem_elements a,(controlGood_spec C allowed K s a).mpr ha⟩

theorem controlPre_mono {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) {X Y : S → Prop} (h : ∀ s, X s → Y s) :
    ∀ s, C.Pre allowed X s → C.Pre allowed Y s := by
  rintro s ⟨hs,a,he,ha,hn,hnext⟩
  exact ⟨hs,a,he,ha,hn,fun t ht => h t (hnext t ht)⟩

def PostfixedControl {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (X : S → Prop) : Prop :=
  ∀ s, X s → C.Pre allowed X s

structure KernelCertificate {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) where
  contains : S → Bool
  fixed : ∀ s, contains s = true ↔ C.Pre allowed (fun t => contains t = true) s
  greatest : ∀ X, PostfixedControl C allowed X → ∀ s, X s → contains s = true

def kernelSize {S : Type u} (F : FiniteCarrier S) (K : S → Bool) : Nat :=
  countTrue F.elements K

/-- Finite synchronous deletion, K_{i+1}=Pre K_i, not an assumed kernel.
The invariant Pre K <= K starts at Safe and is preserved by monotonicity. -/
def descendKernel {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) :
    (fuel : Nat) → (K : S → Bool) →
    (∀ s, controlPreBool C allowed K s = true → K s = true) →
    (∀ X, PostfixedControl C allowed X → ∀ s, X s → K s = true) →
    kernelSize C.states K ≤ fuel → KernelCertificate C allowed
  | 0, K, hpre, hgreat, hsize => by
    have hempty : ∀ s, K s = false := by
      intro s
      cases hs : K s with
      | false => rfl
      | true =>
        have hp : 0 < kernelSize C.states K :=
          countTrue_positive C.states.elements K (C.states.mem_elements s) hs
        omega
    refine ⟨K,?_,hgreat⟩
    intro s
    constructor
    · intro hs; have := hempty s; simp_all
    · intro hs; exact hpre s ((controlPre_spec C allowed K s).mpr hs)
  | fuel+1, K, hpre, hgreat, hsize => by
    match searchFinite C.states (fun s => K s = true ∧ controlPreBool C allowed K s = false) with
    | .absent no =>
      refine ⟨K,?_,hgreat⟩
      intro s
      constructor
      · intro hs
        apply (controlPre_spec C allowed K s).mp
        cases hp : controlPreBool C allowed K s with
        | true => rfl
        | false => exact False.elim (no s ⟨hs,hp⟩)
      · intro hs; exact hpre s ((controlPre_spec C allowed K s).mpr hs)
    | .found s hs =>
      let L := controlPreBool C allowed K
      have hlk : ∀ t, L t = true → K t = true := hpre
      have drop : kernelSize C.states L < kernelSize C.states K := by
        apply countTrue_strict
        · intro t _ ht; exact hlk t ht
        · exact ⟨s,C.states.mem_elements s,hs.2,hs.1⟩
      have hnext : ∀ t, controlPreBool C allowed L t = true → L t = true := by
        intro t ht
        exact (controlPre_spec C allowed K t).mpr
          (controlPre_mono C allowed hlk t ((controlPre_spec C allowed L t).mp ht))
      have gnext : ∀ X, PostfixedControl C allowed X → ∀ t, X t → L t = true := by
        intro X hX t ht
        apply (controlPre_spec C allowed K t).mpr
        exact controlPre_mono C allowed (hgreat X hX) t (hX t ht)
      exact descendKernel C allowed fuel L hnext gnext (by omega)

def computeKernel {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) : KernelCertificate C allowed :=
  descendKernel C allowed (kernelSize C.states C.safe) C.safe
    (fun s h => ((controlPre_spec C allowed C.safe s).mp h).1)
    (fun X hX s hs => (hX s hs).1) (Nat.le_refl _)

/-- The actual synchronous sequence; the recursive constructor skips no Pre steps. -/
def controlStage {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) : Nat → S → Bool
  | 0 => C.safe
  | n+1 => controlPreBool C allowed (controlStage C allowed n)

theorem controlStage_descends {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (n : Nat) :
    ∀ s, controlStage C allowed (n+1) s = true → controlStage C allowed n s = true := by
  induction n with
  | zero => intro s h; exact ((controlPre_spec C allowed C.safe s).mp h).1
  | succ n ih =>
    intro s h
    exact (controlPre_spec C allowed (controlStage C allowed n) s).mpr
      (controlPre_mono C allowed ih s
        ((controlPre_spec C allowed (controlStage C allowed (n+1)) s).mp h))

theorem controlStage_contains_postfixed {S : Type u} {A : Type v} (C : ControlModel S A)
    (allowed : S → A → Bool) (X : S → Prop) (hp : PostfixedControl C allowed X) (n : Nat) :
    ∀ s, X s → controlStage C allowed n s = true := by
  induction n with
  | zero => intro s hs; exact (hp s hs).1
  | succ n ih =>
    intro s hs
    exact (controlPre_spec C allowed (controlStage C allowed n) s).mpr
      (controlPre_mono C allowed ih s (hp s hs))

end TypedWhy
