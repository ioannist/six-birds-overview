import TypedWhy.Horn.Closure
namespace TypedWhy

def hornAdjoin {n : Nat} (P : HornPackage n) (a : Fin n) : HornPackage n :=
  { P with seeds := a :: P.seeds }

theorem hornAdjoin_models {n : Nat} (P : HornPackage n) (a : Fin n) (w : Valuation n) :
    (hornAdjoin P a).Models w ↔ P.Models w ∧ w a = true := by
  constructor
  · intro h
    exact ⟨⟨fun b hb => h.1 b (by simp [hornAdjoin, hb]), h.2⟩,
      h.1 a (by simp [hornAdjoin])⟩
  · rintro ⟨h,ha⟩
    refine ⟨?_,h.2⟩
    intro b hb
    rcases List.mem_cons.mp hb with he | ht
    · simpa [he] using ha
    · exact h.1 b ht

def hornSafeBool {n : Nat} (P : HornPackage n) (K : Fin n → Bool) : Bool :=
  listAll P.denials (fun d => !(listAll d.premises K))

theorem hornSafeBool_spec {n : Nat} (P : HornPackage n) (K : Fin n → Bool) :
    hornSafeBool P K = true ↔ P.DenialSafe (fun a => K a = true) := by
  simp only [hornSafeBool, listAll_spec, boolNot_spec, HornPackage.DenialSafe]

theorem saturation_safe_of_model {n : Nat} {P : HornPackage n}
    (C : HornSaturationCertificate P) {w : Valuation n} (hw : P.Models w) :
    P.DenialSafe (fun a => C.contains a = true) := by
  intro d hd hp
  apply hw.2.2 d hd
  intro a ha
  exact hornProof_sound (C.derives a (hp a ha)) w hw

theorem saturation_is_model {n : Nat} {P : HornPackage n}
    (C : HornSaturationCertificate P)
    (safe : P.DenialSafe (fun a => C.contains a = true)) : P.Models C.contains :=
  ⟨C.closed.1,C.closed.2,safe⟩

theorem horn_consistency {n : Nat} (P : HornPackage n) :
    (∃ w, P.Models w) ↔ P.DenialSafe (fun a => (hornClose P).contains a = true) := by
  constructor
  · rintro ⟨w,hw⟩; exact saturation_safe_of_model (hornClose P) hw
  · intro h; exact ⟨(hornClose P).contains, saturation_is_model (hornClose P) h⟩

theorem horn_forced_iff {n : Nat} (P : HornPackage n) (a : Fin n)
    (ne : ∃ w, P.Models w) :
    (∀ w, P.Models w → w a = true) ↔ (hornClose P).contains a = true := by
  constructor
  · intro h
    exact h _ (saturation_is_model (hornClose P) ((horn_consistency P).mp ne))
  · intro h w hw
    exact hornProof_sound ((hornClose P).derives a h) w hw

theorem horn_possible_iff {n : Nat} (P : HornPackage n) (a : Fin n) :
    (∃ w, P.Models w ∧ w a = true) ↔
    (hornAdjoin P a).DenialSafe (fun b => (hornClose (hornAdjoin P a)).contains b = true) := by
  rw [← horn_consistency]
  constructor
  · rintro ⟨w,hw⟩; exact ⟨w,(hornAdjoin_models P a w).mpr hw⟩
  · rintro ⟨w,hw⟩; exact ⟨w,(hornAdjoin_models P a w).mp hw⟩

theorem horn_impossible_iff {n : Nat} (P : HornPackage n) (a : Fin n) :
    (∀ w, P.Models w → w a = false) ↔
    ¬ (hornAdjoin P a).DenialSafe (fun b => (hornClose (hornAdjoin P a)).contains b = true) := by
  constructor
  · intro h hs
    obtain ⟨w,hw,ha⟩ := (horn_possible_iff P a).mpr hs
    have := h w hw; simp_all
  · intro h w hw
    cases ha : w a with
    | false => rfl
    | true => exact False.elim (h ((horn_possible_iff P a).mp ⟨w,hw,ha⟩))

/-- Main result states the nonvacuity gate only where positive forcing needs it. -/
theorem TW_T1_complete {n : Nat} (P : HornPackage n) :
    ((∃ w, P.Models w) ↔ P.DenialSafe (fun a => (hornClose P).contains a = true)) ∧
    (∀ a, (∃ w, P.Models w) →
      ((∀ w, P.Models w → w a = true) ↔ P.Derivable a)) ∧
    (∀ a, (∃ w, P.Models w ∧ w a = true) ↔
      (hornAdjoin P a).DenialSafe (fun b => (hornClose (hornAdjoin P a)).contains b = true)) := by
  refine ⟨horn_consistency P, ?_, horn_possible_iff P⟩
  intro a ne
  exact (horn_forced_iff P a ne).trans (hornClose_exact P a)

/-- Constructed pair of opposite models, not merely a truth-status flag. -/
def hornOppositeModels {n : Nat} (P : HornPackage n) (a : Fin n)
    (safe : P.DenialSafe (fun b => (hornClose P).contains b = true))
    (absent : (hornClose P).contains a = false)
    (possible : (hornAdjoin P a).DenialSafe
      (fun b => (hornClose (hornAdjoin P a)).contains b = true)) :
    { pair : Valuation n × Valuation n //
      P.Models pair.1 ∧ P.Models pair.2 ∧ pair.1 a = true ∧ pair.2 a = false } := by
  let C := hornClose P
  let Ca := hornClose (hornAdjoin P a)
  have ha := (hornAdjoin_models P a Ca.contains).mp (saturation_is_model Ca possible)
  exact ⟨(Ca.contains,C.contains),ha.1,saturation_is_model C safe,ha.2,absent⟩

structure DenialRefutation {n : Nat} (P : HornPackage n) where
  denial : Denial n
  admitted : denial ∈ P.denials
  premises : ∀ a, a ∈ denial.premises → HornProof P a

theorem DenialRefutation.no_model {n : Nat} {P : HornPackage n}
    (R : DenialRefutation P) : ¬ ∃ w, P.Models w := by
  rintro ⟨w,hw⟩
  exact hw.2.2 R.denial R.admitted (fun a ha => hornProof_sound (R.premises a ha) w hw)

inductive HornConsistency {n : Nat} (P : HornPackage n) : Type where
  | model (valuation : Valuation n) (satisfies : P.Models valuation)
  | refuted (witness : DenialRefutation P)

def decideHornConsistency {n : Nat} (P : HornPackage n) : HornConsistency P := by
  let C := hornClose P
  match searchList (fun d : Denial n => listAll d.premises C.contains = true) P.denials with
  | .found d hd hh =>
    exact .refuted ⟨d,hd,fun a ha => C.derives a ((listAll_spec _ _).mp hh a ha)⟩
  | .absent hn =>
    exact .model C.contains (saturation_is_model C (by
      intro d hd hp
      exact hn d hd ((listAll_spec _ _).mpr hp)))
end TypedWhy
