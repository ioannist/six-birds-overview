import TypedWhy.Horn.Completeness
namespace TypedWhy

/-- A partial checked prefix has only a positive soundness invariant. -/
structure ProofInventory {n : Nat} (P : HornPackage n) where
  contains : Fin n → Bool
  derives : ∀ a, contains a = true → HornProof P a

def emptyInventory {n : Nat} (P : HornPackage n) : ProofInventory P :=
  ⟨fun _ => false,by intro a h; cases h⟩

def inventoryInsert {n : Nat} {P : HornPackage n} (I : ProofInventory P)
    (a : Fin n) (d : HornProof P a) : ProofInventory P := by
  refine ⟨hornInsert I.contains a, ?_⟩
  intro b hb
  by_cases he : b = a
  · subst b; exact d
  · exact I.derives b (by simpa [hornInsert,he] using hb)

/-- Well-typed token syntax. Numeric/source checking precedes its construction.
A rule field is the ACTUAL admitted token, not just a user-provided source label. -/
inductive ProofLine {n : Nat} (P : HornPackage n) where
  | seed (a : Fin n)
  | rule (token : {r : HornRule n // r ∈ P.rules})

def checkProofLine {n : Nat} {P : HornPackage n}
    (I : ProofInventory P) : ProofLine P → Option (ProofInventory P)
  | .seed a => if ha : a ∈ P.seeds then some (inventoryInsert I a (.seed a ha)) else none
  | .rule token =>
      if h : listAll token.val.premises I.contains = true then
        some (inventoryInsert I token.val.conclusion
          (.step token.val token.property (fun a ha =>
            I.derives a ((listAll_spec _ _).mp h a ha))))
      else none

def checkProofLines {n : Nat} {P : HornPackage n} :
    List (ProofLine P) → ProofInventory P → Option (ProofInventory P)
  | [], I => some I
  | line :: rest, I => do
      let next ← checkProofLine I line
      checkProofLines rest next

def proofCheck {n : Nat} (P : HornPackage n) (lines : List (ProofLine P)) (a : Fin n) : Bool :=
  match checkProofLines lines (emptyInventory P) with
  | some I => I.contains a
  | none => false

theorem proofCheck_sound {n : Nat} (P : HornPackage n) (lines : List (ProofLine P)) (a : Fin n)
    (h : proofCheck P lines a = true) : Nonempty (HornProof P a) := by
  cases he : checkProofLines lines (emptyInventory P) with
  | none => simp [proofCheck,he] at h
  | some I => exact ⟨I.derives a (by simpa [proofCheck,he] using h)⟩

def hornClosedBool {n : Nat} (P : HornPackage n) (K : Fin n → Bool) : Bool :=
  listAll P.seeds K && listAll P.rules (fun r => boolImp (listAll r.premises K) (K r.conclusion))

theorem hornClosedBool_spec {n : Nat} (P : HornPackage n) (K : Fin n → Bool) :
    hornClosedBool P K = true ↔ P.Closed (fun a => K a = true) := by
  simp only [hornClosedBool, Bool.and_eq_true, listAll_spec, boolImp_spec, HornPackage.Closed]

/-- The claimed set must match positive proof coverage AND pass every closure gate. -/
def saturationCheck {n : Nat} (P : HornPackage n) (K : Fin n → Bool)
    (lines : List (ProofLine P)) : Option { C : HornSaturationCertificate P // C.contains = K } := do
  let I ← checkProofLines lines (emptyInventory P)
  match searchFinite (finCarrier n) (fun a => K a ≠ I.contains a) with
  | .found _ _ => none
  | .absent same =>
    if hc : hornClosedBool P K = true then
      some ⟨⟨K, (fun a ha => by
        have eq : K a = I.contains a := by
          by_cases e : K a = I.contains a
          · exact e
          · exact False.elim (same a e)
        exact I.derives a (eq.symm.trans ha)), (hornClosedBool_spec P K).mp hc⟩,rfl⟩
    else none

theorem checkedSet_exact {n : Nat} (P : HornPackage n) (K : Fin n → Bool)
    (checked : {C : HornSaturationCertificate P // C.contains = K}) (a : Fin n) :
    K a = true ↔ P.Derivable a := by
  rw [← checked.property]
  exact saturation_iff_derivable checked.val a

/-- A returned saturation record proves both inclusions; metadata alone cannot. -/
theorem TW_T1_checker {n : Nat} (P : HornPackage n) :
    (∀ lines a, proofCheck P lines a = true → P.Derivable a) ∧
    (∀ C : HornSaturationCertificate P, ∀ a, C.contains a = true ↔ P.Derivable a) :=
  ⟨proofCheck_sound P,fun C a => saturation_iff_derivable C a⟩

/-- Negative certification does not add a negative or explosion inference rule. -/
theorem addedAtom_refutation_sound {n : Nat} (P : HornPackage n) (a : Fin n)
    (r : DenialRefutation (hornAdjoin P a)) : ∀ w, P.Models w → w a = false := by
  intro w hw
  cases ha : w a with
  | false => rfl
  | true => exact False.elim (r.no_model ⟨w,(hornAdjoin_models P a w).mpr ⟨hw,ha⟩⟩)
end TypedWhy
