import SurrogatePackaging.Clique

/-! Auxiliary augmented finite-set chains. Degree is the cardinality; empty face is
an auxiliary degree-zero generator. Unreduced simplicial C_j is cardinality j+1,
and its C_0 boundary will be zero. No augmented H_0 is substituted for H_0. -/
namespace SurrogatePackaging
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
abbrev F2 := ZMod 2
abbrev FreeF2 (I : Type) := I →₀ F2
abbrev RawChain (X : Type) := FreeF2 (Finset X)

namespace F2Linear
variable {I M : Type} [AddCommGroup M] [Module F2 M]
theorem twice (v : M) : v + v = 0 := by
  have h : (2 : F2) = 0 := by decide
  simpa only [two_smul, zero_smul] using congrArg (fun a : F2 => a • v) h

theorem free_ext (f g : FreeF2 I →ₗ[F2] M)
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i a
  have hs : Finsupp.single i a = a • Finsupp.single i (1 : F2) := by simp
  rw [hs, map_smul, map_smul, h i]
end F2Linear

namespace RawChain
variable {X Y Z : Type}
def basis (s : Finset X) : RawChain X := Finsupp.single s 1

def boundary : RawChain X →ₗ[F2] RawChain X :=
  Finsupp.linearCombination F2 (fun s => ∑ x ∈ s, basis (s.erase x))

@[simp] theorem boundary_basis (s : Finset X) :
    boundary (basis s) = ∑ x ∈ s, basis (s.erase x) := by
  simp [boundary,basis]
@[simp] theorem boundary_empty : boundary (basis (∅ : Finset X)) = 0 := by simp

def cone (a : X) : RawChain X →ₗ[F2] RawChain X :=
  Finsupp.linearCombination F2 (fun s => if a ∈ s then 0 else basis (insert a s))
@[simp] theorem cone_basis (a : X) (s : Finset X) :
    cone a (basis s) = if a ∈ s then 0 else basis (insert a s) := by simp [cone,basis]

theorem boundary_insert (a : X) (s : Finset X) (ha : a ∉ s) :
    boundary (basis (insert a s)) = basis s + cone a (boundary (basis s)) := by
  rw [boundary_basis, Finset.sum_insert ha, Finset.erase_insert ha, boundary_basis, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hxa : x ≠ a := by intro h; subst x; exact ha hx
  have han : a ∉ s.erase x := by simp [ha]
  rw [Finset.erase_insert_of_ne (Ne.symm hxa)]
  simp [han]

theorem cone_boundary_contains (a : X) (s : Finset X) (ha : a ∈ s) :
    cone a (boundary (basis s)) = basis s := by
  rw [boundary_basis, map_sum]
  rw [Finset.sum_eq_single a]
  · simp [Finset.insert_erase ha]
  · intro b hb hba
    have ham : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba,ha⟩
    simp [ham]
  · exact fun hn => False.elim (hn ha)

/-- The augmented cone equation is proved, not a homotopy certificate premise. -/
theorem boundary_cone (a : X) (c : RawChain X) :
    boundary (cone a c) + cone a (boundary c) = c := by
  have h : boundary.comp (cone a) + (cone a).comp boundary = LinearMap.id := by
    apply F2Linear.free_ext
    intro s
    change boundary (cone a (basis s)) + cone a (boundary (basis s)) = basis s
    by_cases ha : a ∈ s
    · simp [ha,cone_boundary_contains a s ha]
    · rw [cone_basis,if_neg ha,boundary_insert a s ha]
      rw [add_assoc,F2Linear.twice,add_zero]
  exact LinearMap.congr_fun h c

theorem boundary_cone_solve (a : X) (c : RawChain X) :
    boundary (cone a c) = c + cone a (boundary c) := by
  have h := congrArg (fun v => v + cone a (boundary c)) (boundary_cone a c)
  simpa only [add_assoc,F2Linear.twice,add_zero] using h

/-- Double deletion cancels in characteristic two; proved by the insertion recurrence. -/
theorem boundary_squared_basis (s : Finset X) : boundary (boundary (basis s)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [boundary_insert a s ha,map_add,boundary_cone_solve,ih,map_zero,add_zero,F2Linear.twice]

theorem boundary_squared (c : RawChain X) : boundary (boundary c) = 0 := by
  have h : (boundary : RawChain X →ₗ[F2] RawChain X).comp boundary = 0 := by
    apply F2Linear.free_ext
    intro s; exact boundary_squared_basis s
  exact LinearMap.congr_fun h c

/-- The image has its original degree only when vertices do not collapse. -/
def map (f : X → Y) : RawChain X →ₗ[F2] RawChain Y :=
  Finsupp.linearCombination F2 (fun s =>
    if Set.InjOn f (s : Set X) then basis (s.image f) else 0)
@[simp] theorem map_basis (f : X → Y) (s : Finset X) :
    map f (basis s) = if Set.InjOn f (s : Set X) then basis (s.image f) else 0 := by
  simp [map,basis]
@[simp] theorem map_empty (f : X → Y) : map f (basis ∅) = basis ∅ := by
  simp [Set.InjOn]

theorem injOn_insert_iff (f : X → Y) (a : X) (s : Finset X) (ha : a ∉ s) :
    Set.InjOn f (↑(insert a s) : Set X) ↔
      Set.InjOn f (s : Set X) ∧ f a ∉ s.image f := by
  constructor
  · intro h
    refine ⟨fun x hx y hy he => h (by simp [hx]) (by simp [hy]) he, ?_⟩
    intro hm
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    have : a = x := h (by simp) (by simp [hx]) he.symm
    exact ha (this.symm ▸ hx)
  · rintro ⟨h,hn⟩ x hx y hy he
    simp only [Finset.mem_coe,Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (hn (Finset.mem_image.mpr ⟨y,hy,he.symm⟩))
    · exact False.elim (hn (Finset.mem_image.mpr ⟨x,hx,he⟩))
    · exact h hx hy he

/-- Normalized pushforward commutes with insertion-cones, including all degeneracies. -/
theorem map_cone (f : X → Y) (a : X) (c : RawChain X) :
    map f (cone a c) = cone (f a) (map f c) := by
  have h : (map f).comp (cone a) = (cone (f a)).comp (map f) := by
    apply F2Linear.free_ext
    intro s
    change map f (cone a (basis s)) = cone (f a) (map f (basis s))
    by_cases ha : a ∈ s
    · have hf : f a ∈ s.image f := Finset.mem_image.mpr ⟨a,ha,rfl⟩
      by_cases hi : Set.InjOn f (s : Set X) <;> simp [ha,hf,hi]
    · simp only [cone_basis, ha, if_false, map_basis,
        injOn_insert_iff f a s ha, Finset.image_insert]
      by_cases hi : Set.InjOn f (s : Set X) <;>
        by_cases hf : f a ∈ s.image f <;> simp [hi,hf,Finset.image_insert]
  exact LinearMap.congr_fun h c

theorem map_boundary_basis (f : X → Y) (s : Finset X) :
    map f (boundary (basis s)) = boundary (map f (basis s)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hb : basis (insert a s) = cone a (basis s) := by simp [ha]
    rw [boundary_insert a s ha,map_add,map_cone,ih,hb,map_cone,boundary_cone_solve]

theorem map_boundary (f : X → Y) (c : RawChain X) :
    map f (boundary c) = boundary (map f c) := by
  have h : (map f).comp boundary = boundary.comp (map f) := by
    apply F2Linear.free_ext; intro s; exact map_boundary_basis f s
  exact LinearMap.congr_fun h c

@[simp] theorem map_id : map (id : X → X) = LinearMap.id := by
  apply F2Linear.free_ext
  intro s
  change map id (basis s) = basis s
  rw [map_basis]
  simp [Set.InjOn, basis]

theorem map_comp_basis (f : X → Y) (g : Y → Z) (s : Finset X) :
    map (g ∘ f) (basis s) = map g (map f (basis s)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hb : basis (insert a s) = cone a (basis s) := by simp [ha]
    rw [hb,map_cone,map_cone,map_cone,ih]
    rfl

theorem map_comp (f : X → Y) (g : Y → Z) :
    map (g ∘ f) = (map g).comp (map f) := by
  apply F2Linear.free_ext; intro s; exact map_comp_basis f g s

/-- Useful explicit augmented low-dimensional formulas. -/
@[simp] theorem boundary_singleton (x : X) : boundary (basis {x}) = basis ∅ := by simp
@[simp] theorem boundary_pair (x y : X) (h : x ≠ y) :
    boundary (basis {x,y}) = basis {x} + basis {y} := by
  rw [boundary_basis, Finset.sum_insert (by simpa using h)]
  simp only [Finset.sum_singleton]
  rw [Finset.erase_insert (by simpa using h), Finset.erase_insert_of_ne h,
    Finset.erase_singleton, Finset.insert_empty]
  exact add_comm _ _
end RawChain
end
end SurrogatePackaging
