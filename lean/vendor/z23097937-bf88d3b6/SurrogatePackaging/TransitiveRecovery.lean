import SurrogatePackaging.H0Recovery

namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {X : Type}
namespace TransitiveRecovery

set_option maxHeartbeats 800000

/-- A representative is used only to construct a contraction, never as a natural selector. -/
def root (T : Tolerance X) (c : Component T) : X := Quotient.out c
@[simp] theorem root_projection (T : Tolerance X) (c : Component T) :
    componentProjection T (root T c) = c := Quotient.out_eq c

def point (K : Complex X) {j : ℕ} (s : Simplex K j) : X :=
  Classical.choose (Finset.card_pos.mp (by rw [s.property.2]; omega))
theorem point_mem (K : Complex X) {j : ℕ} (s : Simplex K j) : point K s ∈ s.val :=
  Classical.choose_spec (Finset.card_pos.mp (by rw [s.property.2]; omega))

def classOf (T : Tolerance X) {j : ℕ} (s : Simplex (clique T) j) : Component T :=
  componentProjection T (point (clique T) s)

theorem classOf_vertex (T : Tolerance X) {j : ℕ} (s : Simplex (clique T) j)
    (x : X) (hx : x ∈ s.val) : componentProjection T x = classOf T s := by
  apply Quotient.sound
  exact QuotientAtlas.Tolerance.path_implies_exactRepair (QuotientAtlas.Tolerance.Path.edge
    (s.property.1 x hx (point (clique T) s) (point_mem _ s)))

theorem classOf_erase (T : Tolerance X) {j : ℕ} (s : Simplex (clique T) (j+1))
    (x : {x // x ∈ s.val}) : classOf T (Chain.eraseSimplex _ s x) = classOf T s := by
  let u := Chain.eraseSimplex (clique T) s x
  exact classOf_vertex T s (point _ u)
    (Finset.mem_of_mem_erase (point_mem _ u))

def coneFace (T : Tolerance X) (ht : QuotientAtlas.Tolerance.IsTransitive T)
    {j : ℕ} (s : Simplex (clique T) j) :
    (clique T).face (insert (root T (classOf T s)) s.val) := by
  rw [transitive_clique_face T ht]
  intro x hx y hy
  have one : ∀ z ∈ insert (root T (classOf T s)) s.val,
      componentProjection T z = classOf T s := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact root_projection T _
    · exact classOf_vertex T s z hz
  exact (one x hx).trans (one y hy).symm

def cone (T : Tolerance X) (ht : QuotientAtlas.Tolerance.IsTransitive T) (j : ℕ) :
    Chain (clique T) j →ₗ[F2] Chain (clique T) (j+1) :=
  Finsupp.linearCombination F2 (fun s =>
    if h : root T (classOf T s) ∈ s.val then 0 else
      Chain.basis _ ⟨insert (root T (classOf T s)) s.val,coneFace T ht s,by
        rw [Finset.card_insert_of_notMem h,s.property.2]⟩)

theorem embed_cone_basis (T : Tolerance X) (ht : QuotientAtlas.Tolerance.IsTransitive T)
    (j : ℕ) (s : Simplex (clique T) j) :
    Chain.embed _ (j+1) (cone T ht j (Chain.basis _ s)) =
      RawChain.cone (root T (classOf T s)) (RawChain.basis s.val) := by
  by_cases h : root T (classOf T s) ∈ s.val <;>
    simp [cone,Chain.basis,Chain.embed,h,RawChain.cone_basis]

theorem cone_boundary_basis (T : Tolerance X) (ht : QuotientAtlas.Tolerance.IsTransitive T)
    (j : ℕ) (s : Simplex (clique T) (j+1)) :
    Chain.embed _ (j+1) (cone T ht j (Chain.boundary _ j (Chain.basis _ s))) =
      RawChain.cone (root T (classOf T s)) (RawChain.boundary (RawChain.basis s.val)) := by
  rw [Chain.boundary_basis,map_sum,map_sum,RawChain.boundary_basis,map_sum]
  simp only [embed_cone_basis]
  simp_rw [classOf_erase]
  exact Finset.sum_attach s.val (fun x : X =>
    RawChain.cone (root T (classOf T s)) (RawChain.basis (s.val.erase x)))

/-- Explicit componentwise cone contraction, valid for every positive degree. -/
theorem contraction (T : Tolerance X) (ht : QuotientAtlas.Tolerance.IsTransitive T)
    (j : ℕ) (c : Chain (clique T) (j+1)) :
    Chain.boundary _ (j+1) (cone T ht (j+1) c) +
      cone T ht j (Chain.boundary _ j c) = c := by
  have h : (Chain.boundary (clique T) (j+1)).comp (cone T ht (j+1)) +
      (cone T ht j).comp (Chain.boundary (clique T) j) = LinearMap.id := by
    apply F2Linear.free_ext
    intro s
    apply Chain.embed_injective (clique T) (j+1)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    change Chain.embed (clique T) (j+1)
        (Chain.boundary (clique T) (j+1)
            (cone T ht (j+1) (Chain.basis (clique T) s)) +
          cone T ht j
            (Chain.boundary (clique T) j (Chain.basis (clique T) s))) =
      Chain.embed (clique T) (j+1) (Chain.basis (clique T) s)
    rw [map_add, Chain.embed_boundary, embed_cone_basis, cone_boundary_basis,
      Chain.embed_basis]
    exact RawChain.boundary_cone _ _
  exact LinearMap.congr_fun h c

theorem positive_homology_zero (T : Tolerance X)
    (ht : QuotientAtlas.Tolerance.IsTransitive T) (j : ℕ) :
    ∀ a : Homology (clique T) (j+1), a = 0 := by
  intro a
  refine Quotient.inductionOn a ?_
  intro c
  have hp := c.property
  change outgoing (clique T) (j+1) c.val = 0 at hp
  have hraw : RawChain.boundary (Chain.embed (clique T) (j+1) c.val) = 0 := by
    rw [outgoing, if_neg (by omega)] at hp
    simpa only [LinearMap.comp_apply] using hp
  have hd : Chain.boundary (clique T) j c.val = 0 := by
    apply Chain.embed_injective (clique T) j
    simpa only [Chain.embed_boundary] using hraw
  have hc := contraction T ht j c.val
  rw [hd,map_zero,add_zero] at hc
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨cone T ht (j+1) c.val, ?_⟩
  apply Subtype.ext
  exact hc

theorem SPT_T3_transitive_recovery (T : Tolerance X)
    (ht : QuotientAtlas.Tolerance.IsTransitive T) :
    (∀ j, ∀ a : Homology (clique T) (j+1), a = 0) ∧
    Nonempty (Homology (clique T) 0 ≃ₗ[F2] FreeF2 (Component T)) :=
  ⟨positive_homology_zero T ht,H0.SPT_T3_H0_natural_recovery T⟩
end TransitiveRecovery
end
end SurrogatePackaging
