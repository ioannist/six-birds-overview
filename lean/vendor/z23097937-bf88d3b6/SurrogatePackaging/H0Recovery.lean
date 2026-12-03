import SurrogatePackaging.Homology
import SurrogatePackaging.Components

namespace SurrogatePackaging
noncomputable section
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {X Y : Type}

namespace H0

def vertex (K : Complex X) (x : X) : Simplex K 0 :=
  ⟨{x},K.singleton_face x,by simp⟩

theorem every_zero_simplex (K : Complex X) (s : Simplex K 0) :
    ∃ x, s = vertex K x := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp s.property.2
  exact ⟨x,Subtype.ext hx⟩

def zeroVertex (K : Complex X) (s : Simplex K 0) : X :=
  Classical.choose (every_zero_simplex K s)

theorem zeroVertex_spec (K : Complex X) (s : Simplex K 0) :
    s = vertex K (zeroVertex K s) := Classical.choose_spec (every_zero_simplex K s)

@[simp] theorem zeroVertex_vertex (K : Complex X) (x : X) :
    zeroVertex K (vertex K x) = x := by
  have h := congrArg Subtype.val (zeroVertex_spec K (vertex K x))
  exact (Finset.singleton_injective h).symm

def zeroCycle (K : Complex X) : Chain K 0 →ₗ[F2] cycles K 0 :=
  LinearMap.id.codRestrict (cycles K 0) (by intro c; simp [cycles,outgoing])

def classMap (K : Complex X) : Chain K 0 →ₗ[F2] Homology K 0 :=
  (homologyClass K 0).comp (zeroCycle K)

def vertexClass (K : Complex X) (x : X) : Homology K 0 :=
  classMap K (Chain.basis K (vertex K x))

@[simp] theorem classMap_boundary (K : Complex X) (c : Chain K 1) :
    classMap K (Chain.boundary K 0 c) = 0 := by
  have h : zeroCycle K (Chain.boundary K 0 c) = boundaryToCycles K 0 c := by
    apply Subtype.ext; rfl
  change homologyClass K 0 (zeroCycle K (Chain.boundary K 0 c)) = 0
  rw [h,class_boundary]

/-- An edge chain is zero for x=y, so the edge formula also covers loops. -/
def edge (T : Tolerance X) (x y : X) (h : T.r x y) : Chain (clique T) 1 :=
  if he : x = y then 0 else Chain.basis _ ⟨{x,y},by
    intro a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact T.refl _
    · exact h
    · exact T.symm h
    · exact T.refl _, by simp [he]⟩

theorem boundary_edge (T : Tolerance X) (x y : X) (h : T.r x y) :
    Chain.boundary (clique T) 0 (edge T x y h) =
      Chain.basis _ (vertex _ x) + Chain.basis _ (vertex _ y) := by
  by_cases he : x = y
  · subst y; simp [edge,F2Linear.twice]
  · simp only [edge, dif_neg he]
    apply Chain.embed_injective (clique T) 0
    simp only [Chain.embed_boundary, Chain.embed_basis, map_add]
    simpa [vertex] using RawChain.boundary_pair x y he

theorem vertexClass_edge (T : Tolerance X) (x y : X) (h : T.r x y) :
    vertexClass (clique T) x = vertexClass (clique T) y := by
  have he := classMap_boundary (clique T) (edge T x y h)
  rw [boundary_edge,map_add] at he
  change vertexClass (clique T) x + vertexClass (clique T) y = 0 at he
  have := congrArg (fun z => z + vertexClass (clique T) y) he
  simpa only [add_assoc,F2Linear.twice,add_zero,zero_add] using this

def componentClass (T : Tolerance X) : Component T → Homology (clique T) 0 :=
  componentDescend T ⟨vertexClass (clique T),by
    intro x y h
    exact vertexClass_edge T x y h⟩

@[simp] theorem componentClass_projection (T : Tolerance X) (x : X) :
    componentClass T (componentProjection T x) = vertexClass (clique T) x := rfl

def fromComponents (T : Tolerance X) : FreeF2 (Component T) →ₗ[F2] Homology (clique T) 0 :=
  Finsupp.linearCombination F2 (componentClass T)

def componentSum (T : Tolerance X) : Chain (clique T) 0 →ₗ[F2] FreeF2 (Component T) :=
  Finsupp.linearCombination F2 (fun s =>
    Finsupp.single (componentProjection T (zeroVertex (clique T) s)) 1)

@[simp] theorem componentSum_vertex (T : Tolerance X) (x : X) :
    componentSum T (Chain.basis _ (vertex _ x)) =
      Finsupp.single (componentProjection T x) 1 := by simp [componentSum,Chain.basis]

theorem componentSum_boundary (T : Tolerance X) (c : Chain (clique T) 1) :
    componentSum T (Chain.boundary _ 0 c) = 0 := by
  have hm : (componentSum T).comp (Chain.boundary (clique T) 0) = 0 := by
    apply F2Linear.free_ext
    intro s
    obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp s.property.2
    have ht : T.r x y := s.property.1 x (by simp [hs]) y (by simp [hs])
    have se : Chain.basis (clique T) s = edge T x y ht := by
      simp only [edge, dif_neg hxy]
      congr 1
      apply Subtype.ext
      exact hs
    change componentSum T (Chain.boundary _ 0 (Chain.basis _ s)) = 0
    rw [se,boundary_edge,map_add,componentSum_vertex,componentSum_vertex]
    have eqc : componentProjection T x = componentProjection T y :=
      Quotient.sound (QuotientAtlas.Tolerance.path_implies_exactRepair
        (QuotientAtlas.Tolerance.Path.edge ht))
    rw [eqc,F2Linear.twice]
  exact LinearMap.congr_fun hm c

def toComponents (T : Tolerance X) : Homology (clique T) 0 →ₗ[F2] FreeF2 (Component T) :=
  (boundaries (clique T) 0).liftQ
    ((componentSum T).comp (cycles (clique T) 0).subtype) (by
      rintro _ ⟨c,rfl⟩
      exact componentSum_boundary T c)

@[simp] theorem toComponents_classMap (T : Tolerance X) (c : Chain (clique T) 0) :
    toComponents T (classMap (clique T) c) = componentSum T c := rfl

@[simp] theorem toComponents_vertexClass (T : Tolerance X) (x : X) :
    toComponents T (vertexClass (clique T) x) =
      Finsupp.single (componentProjection T x) 1 := by
  exact componentSum_vertex T x

theorem to_from (T : Tolerance X) :
    (toComponents T).comp (fromComponents T) = LinearMap.id := by
  apply F2Linear.free_ext
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  change toComponents T
      (fromComponents T (Finsupp.single (componentProjection T x) 1)) =
    Finsupp.single (componentProjection T x) 1
  rw [show fromComponents T (Finsupp.single (componentProjection T x) 1) =
      componentClass T (componentProjection T x) by simp [fromComponents]]
  rw [componentClass_projection, toComponents_vertexClass]

theorem from_to (T : Tolerance X) :
    (fromComponents T).comp (toComponents T) = LinearMap.id := by
  have hc : (fromComponents T).comp (componentSum T) = classMap (clique T) := by
    apply F2Linear.free_ext
    intro s
    obtain ⟨x,rfl⟩ := every_zero_simplex (clique T) s
    simp [Chain.basis,componentSum,fromComponents,vertexClass]
  apply LinearMap.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro c
  change fromComponents T (componentSum T c.val) = homologyClass (clique T) 0 c
  have h := LinearMap.congr_fun hc c.val
  simpa [classMap,zeroCycle,homologyClass] using h

def linearEquiv (T : Tolerance X) : Homology (clique T) 0 ≃ₗ[F2] FreeF2 (Component T) where
  toLinearMap := toComponents T
  invFun := fromComponents T
  left_inv z := LinearMap.congr_fun (from_to T) z
  right_inv z := LinearMap.congr_fun (to_from T) z

@[simp] theorem map_vertex {K : Complex X} {L : Complex Y} (f : Complex.Map K L) (x : X) :
    Chain.map f 0 (Chain.basis K (vertex K x)) = Chain.basis L (vertex L (f.toFun x)) := by
  simp [Chain.map,Chain.basis,vertex,Set.InjOn]

@[simp] theorem homologyMap_vertex {K : Complex X} {L : Complex Y}
    (f : Complex.Map K L) (x : X) :
    homologyMap f 0 (vertexClass K x) = vertexClass L (f.toFun x) := by
  simp only [vertexClass,classMap,LinearMap.comp_apply,homologyMap_class]
  congr 1
  apply Subtype.ext
  exact map_vertex f x

def freeComponentMap {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    FreeF2 (Component T) →ₗ[F2] FreeF2 (Component S) :=
  Finsupp.lmapDomain F2 F2 (componentMap f)

/-- Canonical H0 comparison is natural. The proof uses representative classes,
not a claim that an enumeration-selected representative is natural. -/
theorem naturality {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    (toComponents S).comp (homologyMap (cliqueMap f) 0) =
      (freeComponentMap f).comp (toComponents T) := by
  have h : ((toComponents S).comp (homologyMap (cliqueMap f) 0)).comp (fromComponents T) =
      ((freeComponentMap f).comp (toComponents T)).comp (fromComponents T) := by
    apply F2Linear.free_ext
    intro c
    refine Quotient.inductionOn c ?_
    intro x
    simp only [LinearMap.comp_apply]
    rw [show (⟦x⟧ : Component T) = componentProjection T x by rfl]
    rw [show fromComponents T (Finsupp.single (componentProjection T x) 1) =
        componentClass T (componentProjection T x) by simp [fromComponents]]
    change toComponents S
        (homologyMap (cliqueMap f) 0 (componentClass T (componentProjection T x))) =
      freeComponentMap f
        (toComponents T (componentClass T (componentProjection T x)))
    rw [componentClass_projection, homologyMap_vertex, toComponents_vertexClass,
      toComponents_vertexClass]
    simp [freeComponentMap, cliqueMap, Paper3.componentMap_on_representative]
  apply LinearMap.ext
  intro z
  have hz := LinearMap.congr_fun h (toComponents T z)
  have hft := LinearMap.congr_fun (from_to T) z
  change fromComponents T (toComponents T z) = z at hft
  simp only [LinearMap.comp_apply] at hz
  rw [hft] at hz
  simpa only [LinearMap.comp_apply] using hz

theorem SPT_T3_H0_natural_recovery (T : Tolerance X) :
    Nonempty (Homology (clique T) 0 ≃ₗ[F2] FreeF2 (Component T)) := ⟨linearEquiv T⟩
end H0
end
end SurrogatePackaging
