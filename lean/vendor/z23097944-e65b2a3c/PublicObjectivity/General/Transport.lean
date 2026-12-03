import PublicObjectivity.General.Access

namespace PublicObjectivity.General

universe u v w x

/-- D4-T4.1: every public transport has the forced value on every reached
readout. -/
theorem T4_1_transport_explicit {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F G : PublicTestSet D)
    (P : PublicTransport F G) (a : W) :
    P.map ⟨pooled F a, ⟨a, rfl⟩⟩ =
      ⟨pooled G a, ⟨a, rfl⟩⟩ := P.commutes a

/-- D4-T4.1: a readout-commuting public transport is unique. -/
theorem T4_1_transport_subsingleton {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F G : PublicTestSet D) :
    Subsingleton (PublicTransport F G) := by
  constructor
  intro P Q
  cases P with
  | mk p hp =>
    cases Q with
    | mk q hq =>
      have heq : p = q := by
        apply _root_.Equiv.ext
        intro y
        obtain ⟨a, ha⟩ := y.2
        have hy : y = ⟨pooled F a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
        subst y
        exact (hp a).trans (hq a).symm
      subst q
      rfl

/-- D4-T4.1: two communities admit a public transport exactly when they
have the same calibrated public kernel. -/
theorem T4_1_transport_iff_kernel {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F G : PublicTestSet D) :
    Nonempty (PublicTransport F G) ↔
      ∀ a b, (publicKernel F a b ↔ publicKernel G a b) := by
  classical
  constructor
  · rintro ⟨P⟩ a b
    constructor
    · intro hF
      have heq : pooled F a = pooled F b := (pooled_eq_iff F a b).mpr hF
      have hmap := congrArg P.map
        (show (⟨pooled F a, ⟨a, rfl⟩⟩ : Set.range (pooled F)) =
          ⟨pooled F b, ⟨b, rfl⟩⟩ from Subtype.ext heq)
      rw [P.commutes a, P.commutes b] at hmap
      exact (pooled_eq_iff G a b).mp (congrArg Subtype.val hmap)
    · intro hG
      have heq : pooled G a = pooled G b := (pooled_eq_iff G a b).mpr hG
      have hmap : P.map ⟨pooled F a, ⟨a, rfl⟩⟩ =
          P.map ⟨pooled F b, ⟨b, rfl⟩⟩ := by
        rw [P.commutes a, P.commutes b]
        exact Subtype.ext heq
      exact (pooled_eq_iff F a b).mp
        (congrArg Subtype.val (P.map.injective hmap))
  · intro hker
    let f : Set.range (pooled F) → Set.range (pooled G) :=
      fun y => ⟨pooled G (Classical.choose y.2),
        ⟨Classical.choose y.2, rfl⟩⟩
    let g : Set.range (pooled G) → Set.range (pooled F) :=
      fun y => ⟨pooled F (Classical.choose y.2),
        ⟨Classical.choose y.2, rfl⟩⟩
    have hf (a : W) : f ⟨pooled F a, ⟨a, rfl⟩⟩ =
        ⟨pooled G a, ⟨a, rfl⟩⟩ := by
      apply Subtype.ext
      apply (pooled_eq_iff G _ _).mpr
      apply (hker _ _).mp
      apply (pooled_eq_iff F _ _).mp
      exact Classical.choose_spec
        (show pooled F a ∈ Set.range (pooled F) from ⟨a, rfl⟩)
    have hg (a : W) : g ⟨pooled G a, ⟨a, rfl⟩⟩ =
        ⟨pooled F a, ⟨a, rfl⟩⟩ := by
      apply Subtype.ext
      apply (pooled_eq_iff F _ _).mpr
      apply (hker _ _).mpr
      apply (pooled_eq_iff G _ _).mp
      exact Classical.choose_spec
        (show pooled G a ∈ Set.range (pooled G) from ⟨a, rfl⟩)
    let e : _root_.Equiv (Set.range (pooled F)) (Set.range (pooled G)) := {
      toFun := f
      invFun := g
      left_inv := by
        intro y
        obtain ⟨a, ha⟩ := y.2
        have hy : y = ⟨pooled F a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
        rw [hy, hf a, hg a]
      right_inv := by
        intro y
        obtain ⟨a, ha⟩ := y.2
        have hy : y = ⟨pooled G a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
        rw [hy, hg a, hf a]
    }
    exact ⟨⟨e, hf⟩⟩

end PublicObjectivity.General
