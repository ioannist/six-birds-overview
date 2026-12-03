import TypedWhy.Horn.Semantics
namespace TypedWhy

def hornMissing {n : Nat} (K : Fin n → Bool) : Nat :=
  countTrue (List.finRange n) (fun a => !(K a))

def hornInsert {n : Nat} (K : Fin n → Bool) (a : Fin n) : Fin n → Bool :=
  fun b => if b = a then true else K b

theorem hornInsert_extensive {n : Nat} (K : Fin n → Bool) (a b : Fin n)
    (hb : K b = true) : hornInsert K a b = true := by
  simp [hornInsert, hb]

theorem hornMissing_insert_lt {n : Nat} (K : Fin n → Bool) (a : Fin n)
    (ha : K a = false) : hornMissing (hornInsert K a) < hornMissing K := by
  apply countTrue_strict
  · intro b _ hb
    by_cases h : b = a
    · simp [hornInsert, h] at hb
    · simpa [hornInsert, h] using hb
  · exact ⟨a, by simp, by simp [hornInsert], by simp [ha]⟩

theorem hornMissing_zero_all {n : Nat} (K : Fin n → Bool)
    (h : hornMissing K ≤ 0) : ∀ a, K a = true := by
  intro a
  cases ha : K a with
  | true => rfl
  | false =>
    have hp : 0 < hornMissing K :=
      countTrue_positive (List.finRange n) (fun b => !(K b)) (a := a)
        (by simp) (by simp [ha])
    omega

/-- Each recursive branch adds an actual missing head, reducing missing atoms. -/
def hornSaturate {n : Nat} (P : HornPackage n) :
    (fuel : Nat) → (K : Fin n → Bool) →
    (∀ a, a ∈ P.seeds → K a = true) →
    (∀ a, K a = true → HornProof P a) →
    hornMissing K ≤ fuel → HornSaturationCertificate P
  | 0, K, hs, ds, hb =>
      ⟨K, ds, ⟨hs, fun r _ _ => hornMissing_zero_all K hb r.conclusion⟩⟩
  | fuel+1, K, hs, ds, hb => by
    match searchList (fun r : HornRule n =>
      listAll r.premises K = true ∧ K r.conclusion = false) P.rules with
    | .absent no =>
      refine ⟨K, ds, ⟨hs, ?_⟩⟩
      intro r hr hp
      have he : listAll r.premises K = true := (listAll_spec _ _).mpr hp
      cases hc : K r.conclusion with
      | true => rfl
      | false => exact False.elim (no r hr ⟨he,hc⟩)
    | .found r hr hh =>
      let d : HornProof P r.conclusion := .step r hr (fun a ha =>
        ds a ((listAll_spec _ _).mp hh.1 a ha))
      have newProofs : ∀ a, hornInsert K r.conclusion a = true → HornProof P a := by
        intro a ha
        by_cases e : a = r.conclusion
        · subst a; exact d
        · exact ds a (by simpa [hornInsert, e] using ha)
      have smaller := hornMissing_insert_lt K r.conclusion hh.2
      exact hornSaturate P fuel (hornInsert K r.conclusion)
        (fun a ha => hornInsert_extensive K r.conclusion a (hs a ha))
        newProofs (by omega)

/-- Actual terminating constructor; no supplied saturation/closure assertion. -/
def hornClose {n : Nat} (P : HornPackage n) : HornSaturationCertificate P :=
  let initial : Fin n → Bool := fun a => decide (a ∈ P.seeds)
  hornSaturate P (hornMissing initial) initial
    (fun _ h => by simpa [initial] using h)
    (fun a h => .seed a (of_decide_eq_true h)) (Nat.le_refl _)

theorem saturation_iff_derivable {n : Nat} {P : HornPackage n}
    (C : HornSaturationCertificate P) (a : Fin n) :
    C.contains a = true ↔ P.Derivable a := by
  constructor
  · intro h; exact ⟨C.derives a h⟩
  · rintro ⟨d⟩; exact hornProof_in_closed d C.closed

theorem saturation_least {n : Nat} {P : HornPackage n}
    (C : HornSaturationCertificate P) {K : Fin n → Prop}
    (hK : P.Closed K) : ∀ a, C.contains a = true → K a :=
  fun a ha => hornProof_in_closed (C.derives a ha) hK

theorem saturation_unique {n : Nat} {P : HornPackage n}
    (C D : HornSaturationCertificate P) : C.contains = D.contains := by
  funext a
  have h1 := saturation_least C D.closed a
  have h2 := saturation_least D C.closed a
  cases hc : C.contains a <;> cases hd : D.contains a <;> simp_all

theorem hornClose_exact {n : Nat} (P : HornPackage n) (a : Fin n) :
    (hornClose P).contains a = true ↔ P.Derivable a :=
  saturation_iff_derivable (hornClose P) a
end TypedWhy
