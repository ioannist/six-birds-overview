import SurrogatePackaging.RawChains

namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {X Y Z : Type}

/-- Nonempty j-simplex. The empty face is in the complex, not a C_0 generator. -/
abbrev Simplex (K : Complex X) (j : ℕ) := {s : Finset X // K.face s ∧ s.card = j + 1}
abbrev Chain (K : Complex X) (j : ℕ) := FreeF2 (Simplex K j)

namespace Chain
variable (K : Complex X)
def basis {j : ℕ} (s : Simplex K j) : Chain K j := Finsupp.single s 1

def embed (j : ℕ) : Chain K j →ₗ[F2] RawChain X :=
  Finsupp.linearCombination F2 (fun s => RawChain.basis s.val)

def project (j : ℕ) : RawChain X →ₗ[F2] Chain K j :=
  Finsupp.linearCombination F2 (fun s =>
    if h : K.face s ∧ s.card = j+1 then basis K ⟨s,h⟩ else 0)

@[simp] theorem embed_basis {j : ℕ} (s : Simplex K j) :
    embed K j (basis K s) = RawChain.basis s.val := by simp [embed,basis]
@[simp] theorem project_basis {j : ℕ} (s : Simplex K j) :
    project K j (RawChain.basis s.val) = basis K s := by
  simp [project,RawChain.basis,s.property,basis]

theorem project_embed (j : ℕ) (c : Chain K j) : project K j (embed K j c) = c := by
  have h : (project K j).comp (embed K j) = LinearMap.id := by
    apply F2Linear.free_ext
    intro s
    change project K j (embed K j (basis K s)) = basis K s
    rw [embed_basis, project_basis]
  exact LinearMap.congr_fun h c

theorem embed_injective (j : ℕ) : Function.Injective (embed K j) := by
  intro c d h
  have := congrArg (project K j) h
  simpa only [project_embed] using this

def eraseSimplex {j : ℕ} (s : Simplex K (j+1)) (x : {x // x ∈ s.val}) : Simplex K j :=
  ⟨s.val.erase x.val,K.downward (Finset.erase_subset _ _) s.property.1,by
    rw [Finset.card_erase_of_mem x.property,s.property.2]; omega⟩

/-- Unreduced differential C_(j+1) -> C_j. There is no augmentation out of C_0. -/
def boundary (j : ℕ) : Chain K (j+1) →ₗ[F2] Chain K j :=
  Finsupp.linearCombination F2 (fun s => ∑ x ∈ s.val.attach, basis K (eraseSimplex K s x))

@[simp] theorem boundary_basis {j : ℕ} (s : Simplex K (j+1)) :
    boundary K j (basis K s) = ∑ x ∈ s.val.attach, basis K (eraseSimplex K s x) := by
  simp [boundary,basis]

theorem embed_boundary (j : ℕ) (c : Chain K (j+1)) :
    embed K j (boundary K j c) = RawChain.boundary (embed K (j+1) c) := by
  have h : (embed K j).comp (boundary K j) = RawChain.boundary.comp (embed K (j+1)) := by
    apply F2Linear.free_ext
    intro s
    simp [basis,boundary,embed,eraseSimplex,RawChain.boundary_basis]
    exact Finset.sum_attach s.val (fun x => RawChain.basis (s.val.erase x))
  exact LinearMap.congr_fun h c

theorem boundary_squared (j : ℕ) (c : Chain K (j+2)) :
    boundary K j (boundary K (j+1) c) = 0 := by
  apply embed_injective K j
  rw [embed_boundary,embed_boundary,RawChain.boundary_squared,map_zero]

def map {K : Complex X} {L : Complex Y} (f : Complex.Map K L) (j : ℕ) :
    Chain K j →ₗ[F2] Chain L j :=
  Finsupp.linearCombination F2 (fun s =>
    if h : Set.InjOn f.toFun (s.val : Set X) then
      basis L ⟨s.val.image f.toFun,f.preserves _ s.property.1,
        (Finset.card_image_iff.mpr h).trans s.property.2⟩ else 0)

theorem map_collapsed {K : Complex X} {L : Complex Y} (f : Complex.Map K L)
    (j : ℕ) (s : Simplex K j) (h : ¬Set.InjOn f.toFun (s.val : Set X)) :
    map f j (basis K s) = 0 := by simp [map,basis,h]

theorem embed_map {K : Complex X} {L : Complex Y} (f : Complex.Map K L)
    (j : ℕ) (c : Chain K j) :
    embed L j (map f j c) = RawChain.map f.toFun (embed K j c) := by
  have h : (embed L j).comp (map f j) = (RawChain.map f.toFun).comp (embed K j) := by
    apply F2Linear.free_ext
    intro s
    by_cases hi : Set.InjOn f.toFun (s.val : Set X) <;>
      simp [map,basis,embed,RawChain.map_basis,hi]
  exact LinearMap.congr_fun h c

theorem map_boundary {K : Complex X} {L : Complex Y} (f : Complex.Map K L)
    (j : ℕ) (c : Chain K (j+1)) :
    map f j (boundary K j c) = boundary L j (map f (j+1) c) := by
  apply embed_injective L j
  rw [embed_map,embed_boundary,RawChain.map_boundary,embed_boundary,embed_map]

@[simp] theorem map_id (j : ℕ) : map (Complex.Map.id K) j = LinearMap.id := by
  apply LinearMap.ext
  intro c
  apply embed_injective K j
  rw [embed_map]
  change RawChain.map (id : X → X) (embed K j c) = embed K j c
  rw [RawChain.map_id]
  exact LinearMap.id_apply _

theorem map_comp {K : Complex X} {L : Complex Y} {M : Complex Z}
    (f : Complex.Map K L) (g : Complex.Map L M) (j : ℕ) :
    map (Complex.Map.comp f g) j = (map g j).comp (map f j) := by
  apply LinearMap.ext
  intro c
  apply embed_injective M j
  simp only [LinearMap.comp_apply,embed_map]
  exact LinearMap.congr_fun (RawChain.map_comp f.toFun g.toFun) _

/-- Every finite-degree group is literally the free F2 module on its simplices. -/
instance finiteDimensional [Fintype X] (j : ℕ) : FiniteDimensional F2 (Chain K j) := by
  classical
  letI : Fintype (Simplex K j) := Fintype.ofFinite _
  infer_instance

theorem zero_above_vertices [Fintype X] (j : ℕ) (h : Fintype.card X ≤ j) :
    Subsingleton (Chain K j) := by
  have he : IsEmpty (Simplex K j) := ⟨fun s => by
    have hs := Finset.card_le_univ s.val
    rw [s.property.2] at hs
    omega⟩
  letI := he
  infer_instance

/-- A genuine conical-complex hypothesis, not a homological vanishing premise. -/
def cone (a : X) (hc : ∀ s, K.face s → K.face (insert a s)) (j : ℕ) :
    Chain K j →ₗ[F2] Chain K (j+1) :=
  Finsupp.linearCombination F2 (fun s => if ha : a ∈ s.val then 0 else
    basis K ⟨insert a s.val,hc _ s.property.1,by
      rw [Finset.card_insert_of_notMem ha,s.property.2]⟩)

theorem embed_cone (a : X) (hc : ∀ s, K.face s → K.face (insert a s))
    (j : ℕ) (c : Chain K j) :
    embed K (j+1) (cone K a hc j c) = RawChain.cone a (embed K j c) := by
  have h : (embed K (j+1)).comp (cone K a hc j) =
      (RawChain.cone a).comp (embed K j) := by
    apply F2Linear.free_ext
    intro s
    by_cases ha : a ∈ s.val <;> simp [cone,basis,embed,ha]
  exact LinearMap.congr_fun h c

theorem cone_contraction_positive (a : X)
    (hc : ∀ s, K.face s → K.face (insert a s)) (j : ℕ) (c : Chain K (j+1)) :
    boundary K (j+1) (cone K a hc (j+1) c) +
      cone K a hc j (boundary K j c) = c := by
  apply embed_injective K (j+1)
  rw [map_add,embed_boundary,embed_cone,embed_cone,embed_boundary]
  exact RawChain.boundary_cone a _
end Chain
end
end SurrogatePackaging
