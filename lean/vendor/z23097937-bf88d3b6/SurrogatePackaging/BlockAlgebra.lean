import SurrogatePackaging.ProductFiltration

namespace SurrogatePackaging.MatrixSupport
noncomputable section
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Finite sums over a component, with an explicit zero-outside extension. -/
theorem sum_subtype (p : X → Prop) [DecidablePred p] (f : X → ℂ) :
    (∑ x : {x // p x}, f x) = ∑ x ∈ Finset.univ.filter p, f x := by
  classical
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx; simp [x.property]
  · intro x hx y hy h; exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x,(Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩
  · intro x hx; rfl

abbrev ClassFiber (T : Tolerance X) (c : Component T) :=
  {x : X // componentProjection T x = c}

/-- A finite dependent product is the finite direct sum of full class matrices.
It does not select an enumeration of any component. -/
abbrev Blocks (T : Tolerance X) :=
  (c : Component T) → Matrix (ClassFiber T c) (ClassFiber T c) ℂ

def restrictBlocks (T : Tolerance X) (A : componentAlgebra T) : Blocks T :=
  fun _ x y => A.val x.val y.val

def assembleBlocks (T : Tolerance X) (B : Blocks T) : componentAlgebra T :=
  ⟨fun x y => if h : componentProjection T x = componentProjection T y then
    B (componentProjection T x) ⟨x,rfl⟩ ⟨y,h.symm⟩ else 0,
    by
      intro x y hn
      change ¬componentProjection T x = componentProjection T y at hn
      simp only [dif_neg hn]⟩

theorem assemble_restrict (T : Tolerance X) (A : componentAlgebra T) :
    assembleBlocks T (restrictBlocks T A) = A := by
  apply Subtype.ext; ext x y
  by_cases h : componentProjection T x = componentProjection T y
  · simp [assembleBlocks, restrictBlocks, h]
  · simp [assembleBlocks, h, A.property x y h]

theorem restrict_assemble (T : Tolerance X) (B : Blocks T) :
    restrictBlocks T (assembleBlocks T B) = B := by
  funext c x y
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  subst c
  simp [restrictBlocks, assembleBlocks, hy]

theorem restrict_mul (T : Tolerance X) (A B : componentAlgebra T) :
    restrictBlocks T (A * B) = restrictBlocks T A * restrictBlocks T B := by
  funext c x y
  change (∑ z : X, A.val x.val z * B.val z y.val) =
    ∑ z : ClassFiber T c, A.val x.val z.val * B.val z.val y.val
  symm
  calc
    _ = ∑ z ∈ Finset.univ.filter (fun z : X => componentProjection T z = c),
          A.val x.val z * B.val z y.val :=
      sum_subtype
        (p := fun z : X => componentProjection T z = c)
        (f := fun z : X => A.val x.val z * B.val z y.val)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : componentProjection T z = c
      · simp [h]
      · have hz' : ¬componentRelation T x.val z := by
          intro he; exact h (he.symm.trans x.property)
        simp [h, A.property x.val z hz']

/-- Actual algebra equivalence, with constructed inverse and multiplication proof. -/
def blockEquiv (T : Tolerance X) : componentAlgebra T ≃ₐ[ℂ] Blocks T where
  toFun := restrictBlocks T
  invFun := assembleBlocks T
  left_inv := assemble_restrict T
  right_inv := restrict_assemble T
  map_mul' := restrict_mul T
  map_add' A B := rfl
  commutes' a := by
    funext c x y
    simp [restrictBlocks, Algebra.algebraMap_eq_smul_one, Matrix.one_apply,
      Subtype.ext_iff]

/-- The actual center as a subalgebra of the ambient matrices. -/
def center (T : Tolerance X) : Subalgebra ℂ (Mat X) where
  carrier := {A | A ∈ componentAlgebra T ∧ ∀ B ∈ componentAlgebra T, A * B = B * A}
  zero_mem' := ⟨(componentAlgebra T).zero_mem, by intro B hB; simp⟩
  one_mem' := ⟨(componentAlgebra T).one_mem, by intro B hB; simp⟩
  add_mem' := by
    rintro A B ⟨hA,cA⟩ ⟨hB,cB⟩
    refine ⟨(componentAlgebra T).add_mem hA hB, ?_⟩
    intro N hN; simp [add_mul, mul_add, cA N hN, cB N hN]
  mul_mem' := by
    rintro A B ⟨hA,cA⟩ ⟨hB,cB⟩
    refine ⟨(componentAlgebra T).mul_mem hA hB, ?_⟩
    intro N hN
    calc
      (A * B) * N = A * (B * N) := mul_assoc _ _ _
      _ = A * (N * B) := by rw [cB N hN]
      _ = (A * N) * B := (mul_assoc _ _ _).symm
      _ = (N * A) * B := by rw [cA N hN]
      _ = N * (A * B) := mul_assoc _ _ _
  algebraMap_mem' a := ⟨(componentAlgebra T).algebraMap_mem a,
    fun B _ => Algebra.commutes a B⟩

theorem center_offdiag (T : Tolerance X) (A : center T) {x y : X} (hxy : x ≠ y) :
    A.val x y = 0 := by
  have hu : unit y y ∈ componentAlgebra T := unit_mem rfl
  have hh := congrArg (fun M : Mat X => M x y) (A.property.2 (unit y y) hu)
  simpa [mul_apply_unit_right, mul_apply_unit_left, hxy] using hh

theorem center_diag_constant (T : Tolerance X) (A : center T)
    {x y : X} (hxy : componentRelation T x y) : A.val x x = A.val y y := by
  have hh := congrArg (fun M : Mat X => M x y)
    (A.property.2 (unit x y) (unit_mem hxy))
  simpa [mul_apply_unit_right, mul_apply_unit_left] using hh

def classDiagonal (T : Tolerance X) (u : Component T → ℂ) : Mat X :=
  Matrix.diagonal (fun x => u (componentProjection T x))

theorem classDiagonal_central (T : Tolerance X) (u : Component T → ℂ) :
    classDiagonal T u ∈ center T := by
  constructor
  · intro x y h
    have hxy : x ≠ y := by intro he; subst y; exact h rfl
    simp [classDiagonal, Matrix.diagonal, hxy]
  · intro B hB
    ext x y
    simp only [classDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : componentRelation T x y
    · dsimp [componentRelation] at h; rw [h]; exact mul_comm _ _
    · rw [hB x y h]; simp

def centerValue (T : Tolerance X) (A : center T) : Component T → ℂ :=
  componentDescend T ⟨fun x => A.val x x, by
    intro x y h
    exact center_diag_constant T A (Quotient.sound
      (QuotientAtlas.Tolerance.path_implies_exactRepair
        (QuotientAtlas.Tolerance.Path.edge h)))⟩

@[simp] theorem centerValue_on_vertex (T : Tolerance X) (A : center T) (x : X) :
    centerValue T A (componentProjection T x) = A.val x x := rfl

/-- Quotient functions correspond to block-scalar diagonals, not to all block matrices. -/
def centerEquiv (T : Tolerance X) : (Component T → ℂ) ≃ₐ[ℂ] center T where
  toFun u := ⟨classDiagonal T u, classDiagonal_central T u⟩
  invFun := centerValue T
  left_inv u := by
    funext c
    obtain ⟨x,rfl⟩ := Paper3.componentProjection_surjective T c
    simp [centerValue, componentDescend, classDiagonal,
      QuotientAtlas.Tolerance.exactRepairMap]
  right_inv A := by
    apply Subtype.ext; ext x y
    by_cases h : x = y
    · subst y; simp [classDiagonal]
    · simp [classDiagonal, Matrix.diagonal, h, center_offdiag T A h]
  map_mul' u v := by
    apply Subtype.ext; ext x y
    simp [classDiagonal, Matrix.diagonal_mul_diagonal]
  map_add' u v := by apply Subtype.ext; ext x y; simp [classDiagonal, Matrix.diagonal_add]
  commutes' a := by
    apply Subtype.ext; ext x y
    simp [classDiagonal, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal]

theorem blockEquiv_star (T : Tolerance X) (A : componentAlgebra T) :
    restrictBlocks T ⟨A.val.conjTranspose, componentAlgebra_adjoint T A.property⟩ =
    fun c => (restrictBlocks T A c).conjTranspose := rfl

theorem center_value_star (T : Tolerance X) (u : Component T → ℂ) :
    (classDiagonal T u).conjTranspose = classDiagonal T (fun c => star (u c)) := by
  ext x y; by_cases h : x = y
  · subst y; simp [classDiagonal]
  · simp [classDiagonal, Matrix.diagonal, Matrix.conjTranspose_apply, h, Ne.symm h]

end
end SurrogatePackaging.MatrixSupport
