import TypedWhy.Horn
import TypedWhy.Models
namespace TypedWhy

/-- List-based total truth test; semantics remains the independently defined Models. -/
def boolImp (a b : Bool) : Bool := !a || b

theorem boolImp_spec (a b : Bool) : boolImp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem boolNot_spec (a : Bool) : (!a) = true ↔ ¬ a = true := by
  cases a <;> decide

def hornModelBool {n : Nat} (P : HornPackage n) (w : Valuation n) : Bool :=
  listAll P.seeds w &&
  (listAll P.rules (fun r => boolImp (listAll r.premises w) (w r.conclusion)) &&
  listAll P.denials (fun d => !(listAll d.premises w)))

theorem hornModelBool_spec {n : Nat} (P : HornPackage n) (w : Valuation n) :
    hornModelBool P w = true ↔ P.Models w := by
  simp only [hornModelBool, Bool.and_eq_true, listAll_spec, boolImp_spec,
    boolNot_spec, HornPackage.Models]

/-- Finite valuation enumeration constructs both Boolean extensions at each atom. -/
def valuationCons {n : Nat} (b : Bool) (w : Valuation n) : Valuation (n+1) :=
  Fin.cases b w

def valuationList : (n : Nat) → List (Valuation n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (valuationList n).flatMap (fun w => [valuationCons false w, valuationCons true w])

theorem valuation_eta {n : Nat} (w : Valuation (n+1)) :
    valuationCons (w 0) (fun i => w i.succ) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem valuationList_complete {n : Nat} (w : Valuation n) : w ∈ valuationList n := by
  induction n with
  | zero =>
    have h : w = (fun i : Fin 0 => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    simp [valuationList, h]
  | succ n ih =>
    have ht := ih (fun i => w i.succ)
    have he := valuation_eta w
    apply List.mem_flatMap.mpr
    refine ⟨(fun i => w i.succ), ht, ?_⟩
    cases h : w 0
    · have he' : valuationCons false (fun i => w i.succ) = w := by simpa [h] using he
      exact List.mem_cons.mpr (Or.inl he'.symm)
    · have he' : valuationCons true (fun i => w i.succ) = w := by simpa [h] using he
      exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr he'.symm))

def hornModels {n : Nat} (P : HornPackage n) : List (Valuation n) :=
  (valuationList n).filter (hornModelBool P)

theorem hornModels_mem {n : Nat} (P : HornPackage n) (w : Valuation n) :
    w ∈ hornModels P ↔ P.Models w := by
  simp [hornModels, valuationList_complete w, hornModelBool_spec]

def hornModelsCoverage {n : Nat} (P : HornPackage n) : Coverage P.Models (hornModels P) where
  sound := fun w h => (hornModels_mem P w).mp h
  covers := fun w h => (hornModels_mem P w).mpr h

/-- The same induction works for every truth assignment preserving actual rules. -/
theorem hornProof_in_closed {n : Nat} {P : HornPackage n} {a : Fin n}
    (d : HornProof P a) {K : Fin n → Prop} (hK : P.Closed K) : K a := by
  induction d with
  | seed a ha => exact hK.1 a ha
  | step r hr ds ih => exact hK.2 r hr ih

theorem hornProof_sound {n : Nat} {P : HornPackage n} {a : Fin n}
    (d : HornProof P a) (w : Valuation n) (hw : P.Models w) : w a = true :=
  hornProof_in_closed d ⟨hw.1,hw.2.1⟩

/-- General model soundness: atomic interpretation is independent of generation. -/
theorem derivation_model_sound {M : Type} {n : Nat} (P : HornPackage n)
    (admitted : M → Prop) (satisfies : M → Fin n → Prop)
    (seedsSound : ∀ m, admitted m → ∀ a, a ∈ P.seeds → satisfies m a)
    (rulesSound : ∀ m, admitted m → ∀ r, r ∈ P.rules →
      (∀ a, a ∈ r.premises → satisfies m a) → satisfies m r.conclusion)
    (a : Fin n) (proof : P.Derivable a) : ∀ m, admitted m → satisfies m a := by
  obtain ⟨d⟩ := proof
  intro m hm
  exact hornProof_in_closed d ⟨seedsSound m hm,rulesSound m hm⟩

theorem TW_T1_sound {n : Nat} (P : HornPackage n) (a : Fin n) :
    P.Derivable a → ∀ w, P.Models w → w a = true := by
  intro h w hw
  obtain ⟨d⟩ := h
  exact hornProof_sound d w hw
end TypedWhy
