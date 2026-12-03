import SurrogatePackaging.Chains

namespace SurrogatePackaging
noncomputable section
open CategoryTheory
attribute [local instance] Classical.propDecidable
variable {X Y Z : Type}

/-- Outgoing differential uses an ambient raw space, but is zero at homological degree 0.
Positive degrees agree with the typed boundary after the proved embedding. -/
def outgoing (K : Complex X) (j : ℕ) : Chain K j →ₗ[F2] RawChain X :=
  if j = 0 then 0 else RawChain.boundary.comp (Chain.embed K j)

def cycles (K : Complex X) (j : ℕ) : Submodule F2 (Chain K j) := (outgoing K j).ker

@[simp] theorem cycles_zero (K : Complex X) : cycles K 0 = ⊤ := by simp [cycles,outgoing]

def boundaryToCycles (K : Complex X) (j : ℕ) : Chain K (j+1) →ₗ[F2] cycles K j :=
  (Chain.boundary K j).codRestrict (cycles K j) (by
    intro c
    change outgoing K j (Chain.boundary K j c) = 0
    by_cases hj : j = 0
    · simp [outgoing,hj]
    · simp only [outgoing,if_neg hj,LinearMap.comp_apply,Chain.embed_boundary]
      exact RawChain.boundary_squared _)

def boundaries (K : Complex X) (j : ℕ) : Submodule F2 (cycles K j) :=
  LinearMap.range (boundaryToCycles K j)

abbrev Homology (K : Complex X) (j : ℕ) := (cycles K j) ⧸ (boundaries K j)

def homologyClass (K : Complex X) (j : ℕ) : cycles K j →ₗ[F2] Homology K j :=
  (boundaries K j).mkQ

@[simp] theorem class_boundary (K : Complex X) (j : ℕ) (c : Chain K (j+1)) :
    homologyClass K j (boundaryToCycles K j c) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨c,rfl⟩

def cycleMap {K : Complex X} {L : Complex Y} (f : Complex.Map K L) (j : ℕ) :
    cycles K j →ₗ[F2] cycles L j :=
  ((Chain.map f j).comp (cycles K j).subtype).codRestrict (cycles L j) (by
    intro c
    change outgoing L j (Chain.map f j c.val) = 0
    by_cases hj : j = 0
    · simp [outgoing,hj]
    · have hc : RawChain.boundary (Chain.embed K j c.val) = 0 := by
        simpa [cycles,outgoing,hj] using c.property
      simp only [outgoing,if_neg hj,LinearMap.comp_apply,Chain.embed_map]
      rw [← RawChain.map_boundary,hc,map_zero])

theorem cycleMap_boundary {K : Complex X} {L : Complex Y} (f : Complex.Map K L)
    (j : ℕ) (c : Chain K (j+1)) :
    cycleMap f j (boundaryToCycles K j c) =
      boundaryToCycles L j (Chain.map f (j+1) c) := by
  apply Subtype.ext
  exact Chain.map_boundary f j c

def homologyMap {K : Complex X} {L : Complex Y} (f : Complex.Map K L) (j : ℕ) :
    Homology K j →ₗ[F2] Homology L j :=
  (boundaries K j).mapQ (boundaries L j) (cycleMap f j) (by
    rintro _ ⟨c,rfl⟩
    exact ⟨Chain.map f (j+1) c, (cycleMap_boundary f j c).symm⟩)

@[simp] theorem homologyMap_class {K : Complex X} {L : Complex Y}
    (f : Complex.Map K L) (j : ℕ) (c : cycles K j) :
    homologyMap f j (homologyClass K j c) = homologyClass L j (cycleMap f j c) := rfl

theorem homologyMap_id (K : Complex X) (j : ℕ) :
    homologyMap (Complex.Map.id K) j = LinearMap.id := by
  apply LinearMap.ext
  intro a
  refine Quotient.inductionOn a ?_
  intro c
  have hc : cycleMap (Complex.Map.id K) j c = c := by
    apply Subtype.ext
    exact LinearMap.congr_fun (Chain.map_id K j) c.val
  change homologyMap (Complex.Map.id K) j (homologyClass K j c) =
    homologyClass K j c
  rw [homologyMap_class, hc]

theorem homologyMap_comp {K : Complex X} {L : Complex Y} {M : Complex Z}
    (f : Complex.Map K L) (g : Complex.Map L M) (j : ℕ) :
    homologyMap (Complex.Map.comp f g) j = (homologyMap g j).comp (homologyMap f j) := by
  apply LinearMap.ext
  intro a
  refine Quotient.inductionOn a ?_
  intro c
  have hc : cycleMap (Complex.Map.comp f g) j c = cycleMap g j (cycleMap f j c) := by
    apply Subtype.ext
    exact LinearMap.congr_fun (Chain.map_comp f g j) c.val
  change homologyMap (Complex.Map.comp f g) j (homologyClass K j c) =
    homologyMap g j (homologyMap f j (homologyClass K j c))
  rw [homologyMap_class, homologyMap_class, homologyMap_class, hc]

/-- A semantic linear category; fields contain operations and proofs, not audit flags. -/
structure F2Space where
  carrier : Type
  [groupInst : AddCommGroup carrier]
  [moduleInst : Module F2 carrier]
attribute [instance] F2Space.groupInst F2Space.moduleInst
instance : CategoryTheory.Category F2Space where
  Hom A B := A.carrier →ₗ[F2] B.carrier
  id _ := LinearMap.id
  comp f g := g.comp f
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

def homologyFunctor (j : ℕ) : CategoryTheory.Functor FiniteComplex F2Space where
  obj K := ⟨Homology K.complex j⟩
  map f := homologyMap f j
  map_id K := homologyMap_id K.complex j
  map_comp f g := homologyMap_comp f g j

def toleranceHomologyFunctor (j : ℕ) : CategoryTheory.Functor FiniteTolerance F2Space :=
  cliqueFunctor ⋙ homologyFunctor j

instance homology_finiteDimensional [Fintype X] (K : Complex X) (j : ℕ) :
    FiniteDimensional F2 (Homology K j) := by
  unfold Homology
  infer_instance

/-- Homology vanishes above the number of vertices, including every degree at empty input. -/
theorem homology_zero_above_vertices [Fintype X] (K : Complex X) (j : ℕ)
    (hj : Fintype.card X ≤ j) : Subsingleton (Homology K j) := by
  letI : Subsingleton (Chain K j) := Chain.zero_above_vertices K j hj
  infer_instance

theorem conical_positive_homology_zero (K : Complex X) (a : X)
    (hc : ∀ s, K.face s → K.face (insert a s)) (j : ℕ) :
    ∀ z : Homology K (j+1), z = 0 := by
  intro z
  refine Quotient.inductionOn z ?_
  intro c
  have hz : Chain.boundary K j c.val = 0 := by
    apply Chain.embed_injective K j
    have cp := c.property
    have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [cycles, LinearMap.mem_ker, outgoing, if_neg hne,
      LinearMap.comp_apply] at cp
    rw [Chain.embed_boundary, map_zero]
    exact cp
  have hh := Chain.cone_contraction_positive K a hc j c.val
  rw [hz,map_zero,add_zero] at hh
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨Chain.cone K a hc (j+1) c.val, ?_⟩
  apply Subtype.ext
  exact hh

theorem SPT_T3_boundary_and_functoriality (K : Complex X) (j : ℕ) :
    (∀ c, Chain.boundary K j (Chain.boundary K (j+1) c) = 0) ∧
      homologyMap (Complex.Map.id K) j = LinearMap.id :=
  ⟨Chain.boundary_squared K j, homologyMap_id K j⟩
end
end SurrogatePackaging
