import AccessRank.General.SignedRank
import SurrogatePackaging.Interleaving
import SurrogatePackaging.Components
import Mathlib.Tactic

namespace AccessRank
namespace ThresholdBridge

open Classical
attribute [local instance] Classical.propDecidable
noncomputable instance {n : ℕ} (d : SurrogatePackaging.Dissimilarity (Fin n))
    (t : SurrogatePackaging.Scale) :
    Fintype (SurrogatePackaging.Component (d.threshold t)) := Fintype.ofFinite _
noncomputable instance {n : ℕ} (d : SurrogatePackaging.Dissimilarity (Fin n))
    (t : SurrogatePackaging.Scale) :
    Fintype (SurrogatePackaging.componentFunctor.obj
      ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) := by
  change Fintype (SurrogatePackaging.Component (d.threshold t))
  infer_instance

/-- The oriented edge set of P10's threshold graph; both ordered directions
and diagonal edges are retained, which does not change its components. -/
def thresholdGraph {n : ℕ} (d : SurrogatePackaging.Dissimilarity (Fin n))
    (t : SurrogatePackaging.Scale) :
    OrientedGraph (Fin n) {p : Fin n × Fin n // d.dist p.1 p.2 ≤ t.val} where
  source e := e.1.1
  target e := e.1.2

variable {n : ℕ} (d : SurrogatePackaging.Dissimilarity (Fin n))
    (t : SurrogatePackaging.Scale)

def thresholdSigned : SignedProbeGraph (thresholdGraph d t) where
  sign := fun _ => 1
  sign_pm := fun _ => Or.inl rfl

private theorem graphWalk_to_tolerancePath {a b : Fin n}
    (w : (thresholdGraph d t).Walk a b) :
    QuotientAtlas.Tolerance.Path (d.threshold t) a b := by
  induction w with
  | nil => exact .refl _
  | snoc w e forward joined ih =>
    cases forward with
    | true =>
      cases joined
      exact .trans ih (.edge e.2)
    | false =>
      cases joined
      apply QuotientAtlas.Tolerance.Path.trans ih
      apply QuotientAtlas.Tolerance.Path.edge
      change d.dist e.1.2 e.1.1 ≤ t.val
      rw [d.symmetric]
      exact e.2

private theorem tolerancePath_to_graphWalk {a b : Fin n}
    (p : QuotientAtlas.Tolerance.Path (d.threshold t) a b) :
    Nonempty ((thresholdGraph d t).Walk a b) := by
  induction p with
  | refl x => exact ⟨.nil x⟩
  | @edge x y h =>
    let e : {p : Fin n × Fin n // d.dist p.1 p.2 ≤ t.val} := ⟨(x, y), h⟩
    exact ⟨.snoc (.nil _) e true rfl⟩
  | trans p q ihp ihq =>
    obtain ⟨wp⟩ := ihp
    obtain ⟨wq⟩ := ihq
    exact ⟨wp.append wq⟩

/-- P10's exact-repair component relation is D2 graph reachability. -/
theorem threshold_component_iff {a b : Fin n} :
    b ∈ (thresholdSigned d t).component a ↔
      SurrogatePackaging.componentProjection (d.threshold t) a =
      SurrogatePackaging.componentProjection (d.threshold t) b := by
  constructor
  · rintro ⟨w⟩
    exact Quotient.sound (QuotientAtlas.Tolerance.path_implies_exactRepair
      (graphWalk_to_tolerancePath d t w))
  · intro h
    exact tolerancePath_to_graphWalk d t
      (QuotientAtlas.Tolerance.exactRepair_implies_path (Quotient.exact h))

/-- P10's `componentFunctor` object at a threshold is in bijection with
the distinct D2 graph components at that threshold. -/
noncomputable def componentEquiv :
    Equiv (SurrogatePackaging.Component (d.threshold t))
    {C : Set (Fin n) // C ∈ (Finset.univ : Finset (Fin n)).image
      (thresholdSigned d t).component} := by
  classical
  let S := thresholdSigned d t
  let T := d.threshold t
  let rep : SurrogatePackaging.Component T → Fin n := fun c =>
    Classical.choose (SurrogatePackaging.Paper3.componentProjection_surjective T c)
  have hrep : ∀ c, SurrogatePackaging.componentProjection T (rep c) = c := fun c =>
    Classical.choose_spec (SurrogatePackaging.Paper3.componentProjection_surjective T c)
  let toComp : SurrogatePackaging.Component T →
      {C // C ∈ Finset.univ.image S.component} := fun c =>
    ⟨S.component (rep c), Finset.mem_image.mpr ⟨rep c, Finset.mem_univ _, rfl⟩⟩
  let fromComp : {C // C ∈ Finset.univ.image S.component} →
      SurrogatePackaging.Component T := fun C =>
    SurrogatePackaging.componentProjection T
      (Classical.choose (Finset.mem_image.mp C.2))
  refine ⟨toComp, fromComp, ?_, ?_⟩
  · intro c
    change SurrogatePackaging.componentProjection T
      (Classical.choose (Finset.mem_image.mp (toComp c).2)) = c
    let a := Classical.choose (Finset.mem_image.mp (toComp c).2)
    have ha : S.component a = S.component (rep c) := by
      exact (Classical.choose_spec (Finset.mem_image.mp (toComp c).2)).2
    have hmem : rep c ∈ S.component a := by rw [ha]; exact ⟨.nil _⟩
    have hp := (threshold_component_iff d t).mp hmem
    exact hp.trans (hrep c)
  · intro C
    apply Subtype.ext
    let a := Classical.choose (Finset.mem_image.mp C.2)
    have ha : S.component a = C.1 :=
      (Classical.choose_spec (Finset.mem_image.mp C.2)).2
    have hp : SurrogatePackaging.componentProjection T (rep (fromComp C)) =
        SurrogatePackaging.componentProjection T a := hrep _
    have hmem : a ∈ S.component (rep (fromComp C)) :=
      (threshold_component_iff d t).mpr hp
    obtain ⟨w⟩ := hmem
    change S.component (rep (fromComp C)) = C.1
    exact (S.component_eq_of_walk w).trans ha

/-- J7: D2's graph component count is the cardinality of P10's
`componentFunctor` object on `thresholdPersistence d` at scale `t`. -/
theorem componentCount_eq_P10 :
    (thresholdSigned d t).componentCount =
      Fintype.card (SurrogatePackaging.componentFunctor.obj
        ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) := by
  classical
  have h := Fintype.card_congr (componentEquiv d t)
  simp only [Fintype.card_coe] at h
  change Fintype.card (SurrogatePackaging.Component (d.threshold t)) =
    (thresholdSigned d t).componentCount at h
  exact h.symm

/-- J7 pointwise signed tolerance bridge, with `β₀` read from P10's
component functor. -/
theorem access_rank_eq_P10_beta0_iff_balanced
    (S : SignedProbeGraph (thresholdGraph d t)) :
    S.accessPresentation.accessRank = Fintype.card (Fin n) -
      Fintype.card (SurrogatePackaging.componentFunctor.obj
        ((SurrogatePackaging.Persistence.thresholdPersistence d).obj t)) ↔
      ∀ b, S.BalancedAt b := by
  have hcount : S.componentCount = (thresholdSigned d t).componentCount := rfl
  rw [← componentCount_eq_P10 d t, ← hcount]
  exact S.access_rank_eq_component_count_iff_balanced

end ThresholdBridge
end AccessRank
