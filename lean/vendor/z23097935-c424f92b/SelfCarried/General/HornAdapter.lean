import SelfCarried.General.Graph
import TypedWhy.Horn.Closure
import Mathlib.Tactic

namespace SelfCarried

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

/-- D1-T1.3: translate a named D1 rule through an enumeration of C. -/
noncomputable def Rules.hornRule (Q : Rules C R) {n : Nat} (e : C ≃ Fin n)
    (r : R) : TypedWhy.HornRule n where
  tokenId := 0
  premises := ((Q.premises r).image e).toList
  conclusion := e (Q.output r)
  source := ⟨0, 0⟩

/-- D1-T1.3: the translated positive Horn package has no denials. -/
noncomputable def Rules.hornPackage (Q : Rules C R) {n : Nat} (e : C ≃ Fin n)
    (B : Finset C) : TypedWhy.HornPackage n where
  seeds := (B.image e).toList
  rules := (Finset.univ : Finset R).toList.map (Q.hornRule e)
  denials := []

/-- D1-T1.3: B1's independently computed Horn closure agrees with D1
declared reachability for the rule package translated along `e`. -/
theorem Rules.hornClose_iff_reach (Q : Rules C R) {n : Nat}
    (e : C ≃ Fin n) (B : Finset C) (x : C) :
    (TypedWhy.hornClose (Q.hornPackage e B)).contains (e x) = true ↔
      x ∈ Q.Reach B := by
  let P := Q.hornPackage e B
  let H := TypedWhy.hornClose P
  constructor
  · intro hx
    have hclosed : P.Closed (fun i => e.symm i ∈ Q.Reach B) := by
      constructor
      · intro i hi
        have hi' : i ∈ B.image e := by simpa [P, Rules.hornPackage] using hi
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp hi'
        have : e.symm i = b := by rw [← hbi]; simp
        rw [this]
        exact (Q.reach_extensive_closed B).1 hb
      · intro rule hr hp
        have hr' : rule ∈ (Finset.univ : Finset R).toList.map (Q.hornRule e) := by
          simpa [P, Rules.hornPackage] using hr
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr'
        have hbase : ∀ c ∈ Q.premises r, c ∈ Q.Reach B := by
          intro c hc
          have hci : e c ∈ (Q.hornRule e r).premises := by
            simp [Rules.hornRule, hc]
          have := hp (e c) hci
          simpa using this
        have hout := (Q.reach_extensive_closed B).2
          (Q.premises r) (Q.output r) ⟨r, rfl, rfl⟩ hbase
        simpa [Rules.hornRule] using hout
    have := TypedWhy.saturation_least H hclosed (e x) hx
    simpa using this
  · intro hx
    apply Q.reach_least B {c | H.contains (e c) = true}
    · intro c hc
      have hi : e c ∈ P.seeds := by
        change c ∈ B at hc
        simp [P, Rules.hornPackage, hc]
      exact H.closed.1 (e c) hi
    · intro F c hrule hp
      obtain ⟨r, hF, ho⟩ := hrule
      subst F
      subst c
      have hr : Q.hornRule e r ∈ P.rules := by
        simp [P, Rules.hornPackage]
      apply H.closed.2 (Q.hornRule e r) hr
      intro i hi
      have hi' : i ∈ (Q.premises r).image e := by
        simpa [Rules.hornRule] using hi
      obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp hi'
      have := hp a ha
      simpa [Rules.hornRule, ← hai] using this
    · exact hx

end SelfCarried
