import AccessRank.Presheaf
import Mathlib.LinearAlgebra.Quotient.Basic

namespace AccessRank

universe u v w

/-- D2-D5: a finite cover with declared overlap pairs and triples, and chosen
contexts below their incident cover pieces. -/
structure FiniteCover (P : Type u) [PartialOrder P] (I : Type v)
    [LinearOrder I] [Fintype I] where
  piece : I → P
  pairs : Finset (I × I)
  pair_order : ∀ p ∈ pairs, p.1 < p.2
  overlap : {p : I × I // p ∈ pairs} → P
  overlap_left : ∀ p, overlap p ≤ piece p.1.1
  overlap_right : ∀ p, overlap p ≤ piece p.1.2
  triples : Finset (I × I × I)
  triple_order : ∀ t ∈ triples, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  triple_pairs : ∀ t ∈ triples,
    (t.1, t.2.1) ∈ pairs ∧ (t.1, t.2.2) ∈ pairs ∧ (t.2.1, t.2.2) ∈ pairs
  tripleOverlap : {t : I × I × I // t ∈ triples} → P
  triple_le_ij : ∀ t,
    tripleOverlap t ≤ overlap ⟨(t.1.1, t.1.2.1), (triple_pairs t.1 t.2).1⟩
  triple_le_ik : ∀ t,
    tripleOverlap t ≤ overlap ⟨(t.1.1, t.1.2.2), (triple_pairs t.1 t.2).2.1⟩
  triple_le_jk : ∀ t,
    tripleOverlap t ≤ overlap ⟨(t.1.2.1, t.1.2.2), (triple_pairs t.1 t.2).2.2⟩

namespace FiniteCover

variable {P : Type u} [PartialOrder P] {I : Type v} [LinearOrder I] [Fintype I]
    (C : FiniteCover P I)

/-- D2-D5: the declared overlap-pair index type. -/
abbrev PairIndex := {p : I × I // p ∈ C.pairs}

/-- D2-D5: the declared overlap-triple index type. -/
abbrev TripleIndex := {t : I × I × I // t ∈ C.triples}

def pairIJ (t : C.TripleIndex) : C.PairIndex :=
  ⟨(t.1.1, t.1.2.1), (C.triple_pairs t.1 t.2).1⟩

def pairIK (t : C.TripleIndex) : C.PairIndex :=
  ⟨(t.1.1, t.1.2.2), (C.triple_pairs t.1 t.2).2.1⟩

def pairJK (t : C.TripleIndex) : C.PairIndex :=
  ⟨(t.1.2.1, t.1.2.2), (C.triple_pairs t.1 t.2).2.2⟩

variable {V : P → Type w} [∀ U, AddCommGroup (V U)]
    [∀ U, Module ℚ (V U)] [∀ U, FiniteDimensional ℚ (V U)]
    (S : StatePresheaf V)

/-- D2-D5: degree-zero cochains on the declared cover. -/
abbrev C0 := ∀ i : I, V (C.piece i)

/-- D2-D5: degree-one cochains on exactly the declared pairs. -/
abbrev C1 := ∀ e : C.PairIndex, V (C.overlap e)

/-- D2-D5: degree-two cochains on exactly the declared triples. -/
abbrev C2 := ∀ t : C.TripleIndex, V (C.tripleOverlap t)

/-- D2-D5: the linear pairwise overlap-defect map. -/
def delta0 : C.C0 (V := V) →ₗ[ℚ] C.C1 (V := V) where
  toFun a e := S.res (C.overlap_left e) (a e.1.1) -
    S.res (C.overlap_right e) (a e.1.2)
  map_add' a b := by
    ext e
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' c a := by
    ext e
    simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

/-- D2-D5: the linear alternating triple-overlap map, in `jk - ik + ij`
order with all entries restricted to the chosen triple context. -/
def delta1 : C.C1 (V := V) →ₗ[ℚ] C.C2 (V := V) where
  toFun c t :=
    S.res (C.triple_le_jk t) (c (C.pairJK t)) -
    S.res (C.triple_le_ik t) (c (C.pairIK t)) +
    S.res (C.triple_le_ij t) (c (C.pairIJ t))
  map_add' a b := by
    ext t
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' c a := by
    ext t
    simp only [Pi.smul_apply, map_smul, smul_sub, smul_add, RingHom.id_apply]

/-- D2-D5: the two declared defect maps form a complex. -/
theorem delta1_comp_delta0 : (C.delta1 S).comp (C.delta0 S) = 0 := by
  apply LinearMap.ext
  intro a
  funext t
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  change
    S.res (C.triple_le_jk t)
        (S.res (C.overlap_left (C.pairJK t)) (a t.1.2.1) -
         S.res (C.overlap_right (C.pairJK t)) (a t.1.2.2)) -
      S.res (C.triple_le_ik t)
        (S.res (C.overlap_left (C.pairIK t)) (a t.1.1) -
         S.res (C.overlap_right (C.pairIK t)) (a t.1.2.2)) +
      S.res (C.triple_le_ij t)
        (S.res (C.overlap_left (C.pairIJ t)) (a t.1.1) -
         S.res (C.overlap_right (C.pairIJ t)) (a t.1.2.1)) = 0
  have hj :
      S.res (C.triple_le_jk t)
          (S.res (C.overlap_left (C.pairJK t)) (a t.1.2.1)) =
        S.res (C.triple_le_ij t)
          (S.res (C.overlap_right (C.pairIJ t)) (a t.1.2.1)) := by
    calc
      _ = S.res ((C.triple_le_jk t).trans (C.overlap_left (C.pairJK t)))
          (a t.1.2.1) := S.res_twice _ _ _
      _ = S.res ((C.triple_le_ij t).trans (C.overlap_right (C.pairIJ t)))
          (a t.1.2.1) := rfl
      _ = _ := (S.res_twice _ _ _).symm
  have hk :
      S.res (C.triple_le_jk t)
          (S.res (C.overlap_right (C.pairJK t)) (a t.1.2.2)) =
        S.res (C.triple_le_ik t)
          (S.res (C.overlap_right (C.pairIK t)) (a t.1.2.2)) := by
    calc
      _ = S.res ((C.triple_le_jk t).trans (C.overlap_right (C.pairJK t)))
          (a t.1.2.2) := S.res_twice _ _ _
      _ = S.res ((C.triple_le_ik t).trans (C.overlap_right (C.pairIK t)))
          (a t.1.2.2) := rfl
      _ = _ := (S.res_twice _ _ _).symm
  have hi :
      S.res (C.triple_le_ik t)
          (S.res (C.overlap_left (C.pairIK t)) (a t.1.1)) =
        S.res (C.triple_le_ij t)
          (S.res (C.overlap_left (C.pairIJ t)) (a t.1.1)) := by
    calc
      _ = S.res ((C.triple_le_ik t).trans (C.overlap_left (C.pairIK t)))
          (a t.1.1) := S.res_twice _ _ _
      _ = S.res ((C.triple_le_ij t).trans (C.overlap_left (C.pairIJ t)))
          (a t.1.1) := rfl
      _ = _ := (S.res_twice _ _ _).symm
  simp only [map_sub]
  rw [hj, hk, hi]
  abel

/-- D2-D5: the pair defect viewed as a map into triple-closed data. -/
def delta0ToKer : C.C0 (V := V) →ₗ[ℚ] (C.delta1 S).ker where
  toFun a := ⟨C.delta0 S a, by
    have h := congrArg (fun f : C.C0 (V := V) →ₗ[ℚ] C.C2 (V := V) => f a)
      (C.delta1_comp_delta0 S)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h⟩
  map_add' a b := by
    apply Subtype.ext
    simp
  map_smul' c a := by
    apply Subtype.ext
    simp

/-- D2-D5: compatible local families are the kernel of the pair defect. -/
abbrev H0 : Type _ := (C.delta0 S).ker

/-- D2-D5: first cohomology is the triple-closed overlap data modulo pair
defects. The presheaf laws imply every pair defect is triple-closed. -/
abbrev H1 : Type _ := (C.delta1 S).ker ⧸ (C.delta0ToKer S).range

/-- D2-D5: an overlap datum is solvable exactly when it is a pair defect. -/
def Solvable (c : C.C1 (V := V)) : Prop := c ∈ (C.delta0 S).range

end FiniteCover

end AccessRank
