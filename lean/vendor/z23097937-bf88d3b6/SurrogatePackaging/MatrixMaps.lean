import SurrogatePackaging.MatrixSupport

namespace SurrogatePackaging.MatrixSupport
noncomputable section
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Rows are target vertices, columns source vertices. No normalization is inserted. -/
def incidence (f : X → Y) : Matrix Y X ℂ := fun y x => if f x = y then 1 else 0

def push (f : X → Y) (A : Mat X) : Mat Y :=
  incidence f * A * (incidence f).conjTranspose

def pushLinear (f : X → Y) : Mat X →ₗ[ℂ] Mat Y where
  toFun := push f
  map_add' A B := by
    unfold push
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a A := by simp [push, Matrix.mul_smul, Matrix.smul_mul]

theorem push_entry (f : X → Y) (A : Mat X) (y z : Y) :
    push f A y z = ∑ i : X, ∑ j : X, if f i = y ∧ f j = z then A i j else 0 := by
  simp only [push, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hy : f i = y <;> by_cases hz : f j = z <;> simp [incidence,hy,hz]

@[simp] theorem push_unit (f : X → Y) (x y : X) :
    push f (unit x y) = unit (f x) (f y) := by
  ext i j
  rw [push_entry]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [unit_apply, eq_comm]
    · intro b hb hby
      simp [unit, Matrix.single_apply, Ne.symm hby]
    · simp
  · intro a ha hax
    apply Finset.sum_eq_zero
    intro b hb
    simp [unit, Matrix.single_apply, Ne.symm hax]
  · simp

@[simp] theorem incidence_id : incidence (id : X → X) = 1 := by
  ext i j; simp [incidence, Matrix.one_apply, eq_comm]

theorem incidence_comp (f : X → Y) (g : Y → Z) :
    incidence (g ∘ f) = incidence g * incidence f := by
  ext z x
  simp [incidence, Matrix.mul_apply, Function.comp_def]

@[simp] theorem push_zero (f : X → Y) : push f (0 : Mat X) = 0 := by
  simp [push]

@[simp] theorem push_id (A : Mat X) : push id A = A := by simp [push]

theorem push_comp (f : X → Y) (g : Y → Z) (A : Mat X) :
    push (g ∘ f) A = push g (push f A) := by
  unfold push
  rw [incidence_comp f g, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem push_adjoint (f : X → Y) (A : Mat X) :
    push f A.conjTranspose = (push f A).conjTranspose := by
  simp only [push, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc]

theorem push_supported {T : Tolerance X} {S : Tolerance Y}
    (f : ToleranceMap T S) {A : Mat X} (hA : A ∈ support T.r) :
    push f.toFun A ∈ support S.r := by
  intro y z h
  rw [push_entry]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hf : f.toFun i = y ∧ f.toFun j = z
  · have hn : ¬T.r i j := by
      intro ht
      have hs := f.preserves ht
      rw [hf.1,hf.2] at hs
      exact h hs
    simp [hf, hA i j hn]
  · simp [hf]

def supportedMap {T : Tolerance X} {S : Tolerance Y} (f : ToleranceMap T S) :
    support T.r →ₗ[ℂ] support S.r where
  toFun A := ⟨push f.toFun A.val,push_supported f A.property⟩
  map_add' A B := by apply Subtype.ext; exact (pushLinear f.toFun).map_add _ _
  map_smul' a A := by apply Subtype.ext; exact (pushLinear f.toFun).map_smul a A.val

theorem supportedMap_id (T : Tolerance X) :
    supportedMap (ToleranceMap.id T) = LinearMap.id := by
  apply LinearMap.ext
  intro A
  apply Subtype.ext
  exact push_id A.val

theorem supportedMap_comp {T : Tolerance X} {S : Tolerance Y} {U : Tolerance Z}
    (f : ToleranceMap T S) (g : ToleranceMap S U) :
    (supportedMap g).comp (supportedMap f) = supportedMap (ToleranceMap.comp f g) := by
  apply LinearMap.ext
  intro A
  apply Subtype.ext
  exact (push_comp f.toFun g.toFun A.val).symm

/-- This is a functor to complex vector spaces. Its maps additionally have the
concrete complete-positivity theorem below, not unearned unital algebra status. -/
def matrixSupportFunctor : CategoryTheory.Functor FiniteTolerance (ModuleCat ℂ) where
  obj T := ModuleCat.of ℂ (support T.tolerance.r)
  map f := ModuleCat.ofHom (supportedMap f)
  map_id T := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    exact push_id A.val
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    exact push_comp f.toFun g.toFun A.val

/-- Matrix amplification, flattened using (ancilla index, vertex). -/
def amplify (L : Mat X →ₗ[ℂ] Mat Y) (n : ℕ)
    (A : Mat (Fin n × X)) : Mat (Fin n × Y) :=
  fun p q => L (fun x x' => A (p.1,x) (q.1,x')) p.2 q.2

def CompletelyPositive (L : Mat X →ₗ[ℂ] Mat Y) : Prop :=
  ∀ (n : ℕ) (A : Mat (Fin n × X)), A.PosSemidef → (amplify L n A).PosSemidef

def Positive (L : Mat X →ₗ[ℂ] Mat Y) : Prop :=
  ∀ A, A.PosSemidef → (L A).PosSemidef

theorem completelyPositive_positive {L : Mat X →ₗ[ℂ] Mat Y}
    (hL : CompletelyPositive L) : Positive L := by
  intro A hA
  have h := hL 1 (A.submatrix Prod.snd Prod.snd) (hA.submatrix Prod.snd)
  have hh := h.submatrix (fun y => ((0 : Fin 1),y))
  simpa [amplify, Matrix.submatrix] using hh

/-- I_n tensor V_f, explicitly; all finite amplification levels are covered. -/
def amplifiedIncidence (f : X → Y) (n : ℕ) : Matrix (Fin n × Y) (Fin n × X) ℂ :=
  fun p q => if p.1 = q.1 then incidence f p.2 q.2 else 0

theorem amplify_push (f : X → Y) (n : ℕ) (A : Mat (Fin n × X)) :
    amplify (pushLinear f) n A =
      amplifiedIncidence f n * A * (amplifiedIncidence f n).conjTranspose := by
  ext p q
  rcases p with ⟨a,y⟩; rcases q with ⟨b,z⟩
  simp [amplify, pushLinear, push, amplifiedIncidence, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c hc hcb
    simp [Ne.symm hcb]
  · simp

theorem push_completelyPositive (f : X → Y) : CompletelyPositive (pushLinear f) := by
  intro n A hA
  rw [amplify_push]
  exact hA.mul_mul_conjTranspose_same (amplifiedIncidence f n)

theorem incidence_gram (f : X → Y) (x y : X) :
    ((incidence f).conjTranspose * incidence f) x y = if f x = f y then 1 else 0 := by
  by_cases h : f x = f y <;>
    simp [incidence, Matrix.mul_apply, Matrix.conjTranspose_apply, h, eq_comm]

theorem incidence_isometry (f : X → Y) (hf : Function.Injective f) :
    (incidence f).conjTranspose * incidence f = 1 := by
  ext x y
  rw [incidence_gram]
  simp [hf.eq_iff, Matrix.one_apply]

theorem push_mul_of_injective (f : X → Y) (hf : Function.Injective f) (A B : Mat X) :
    push f (A * B) = push f A * push f B := by
  have hg := incidence_isometry f hf
  simp only [push]
  calc
    incidence f * (A * B) * (incidence f).conjTranspose =
        incidence f * A * ((incidence f).conjTranspose * incidence f) * B *
        (incidence f).conjTranspose := by
          rw [hg]
          simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    _ = (incidence f * A * (incidence f).conjTranspose) *
        (incidence f * B * (incidence f).conjTranspose) := by
          simp only [Matrix.mul_assoc]

theorem multiplicative_iff_injective (f : X → Y) :
    (∀ A B, push f (A * B) = push f A * push f B) ↔ Function.Injective f := by
  refine ⟨?_,fun h => push_mul_of_injective f h⟩
  intro h x y hf
  by_contra hn
  have hh := h (unit x x) (unit y y)
  have he := congrArg (fun A : Mat Y => A (f x) (f x)) hh
  simp only [unit_mul, if_neg hn, push_zero, push_unit, hf, if_pos rfl] at he
  simpa [unit] using he

/-- Failure of injectivity is already detected on always-supported diagonal units. -/
theorem supported_multiplicative_iff_injective (T : Tolerance X) (f : X → Y) :
    (∀ A ∈ support T.r, ∀ B ∈ support T.r,
      push f (A * B) = push f A * push f B) ↔ Function.Injective f := by
  constructor
  · intro h x y hf
    by_contra hn
    have hh := h (unit x x) (unit_mem (T.refl x)) (unit y y) (unit_mem (T.refl y))
    have he := congrArg (fun A : Mat Y => A (f x) (f x)) hh
    simp only [unit_mul, if_neg hn, push_zero, push_unit, hf, if_pos rfl] at he
    simpa [unit] using he
  · intro h A hA B hB; exact push_mul_of_injective f h A B

theorem push_one_entry (f : X → Y) (y z : Y) :
    push f 1 y z = if y = z then
      ((Finset.univ.filter (fun x => f x = y)).card : ℂ) else 0 := by
  rw [push_entry]
  by_cases h : y = z
  · subst z
    rw [if_pos rfl]
    have hs : (∑ i : X, ∑ j : X,
        if f i = y ∧ f j = y then (1 : Mat X) i j else 0) =
        ∑ i : X, if f i = y then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hiy : f i = y
      · simp only [hiy, true_and, if_pos]
        rw [Finset.sum_eq_single i]
        · simp [hiy]
        · intro j hj hji
          simp [Ne.symm hji]
        · simp
      · simp [Matrix.one_apply, hiy]
    rw [hs]
    simpa using (Finset.sum_boole (R := ℂ) (fun i : X => f i = y) Finset.univ)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hij : i = j
    · subst j
      by_cases hc : f i = y ∧ f i = z
      · exact (h (hc.1.symm.trans hc.2)).elim
      · simp [Matrix.one_apply, hc]
    · simp [Matrix.one_apply, hij]

theorem unital_iff_bijective (f : X → Y) :
    push f 1 = 1 ↔ Function.Bijective f := by
  constructor
  · intro h
    have hfib (y : Y) : ∃ x : X, Finset.univ.filter (fun a => f a = y) = {x} := by
      have hh := congrArg (fun A : Mat Y => A y y) h
      simp only [push_one_entry, if_pos rfl, Matrix.one_apply_eq] at hh
      have hn : (Finset.univ.filter (fun a => f a = y)).card = 1 := by exact_mod_cast hh
      exact Finset.card_eq_one.mp hn
    constructor
    · intro x x' he
      obtain ⟨a,ha⟩ := hfib (f x)
      have hx : x = a := by
        apply Finset.mem_singleton.mp; rw [← ha]; simp
      have hx' : x' = a := by
        apply Finset.mem_singleton.mp; rw [← ha]; simp [he]
      exact hx.trans hx'.symm
    · intro y
      obtain ⟨x,hx⟩ := hfib y
      have hm : x ∈ Finset.univ.filter (fun a => f a = y) := by rw [hx]; simp
      exact ⟨x,(Finset.mem_filter.mp hm).2⟩
  · intro hf
    ext y z
    rw [push_one_entry]
    by_cases h : y = z
    · subst z
      obtain ⟨x,hx⟩ := hf.2 y
      have hs : Finset.univ.filter (fun a => f a = y) = {x} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hf.1 (h.trans hx.symm), fun h => h ▸ hx⟩
      simp [hs]
    · simp [h, Matrix.one_apply]

def imageProjection (f : X → Y) : Mat Y :=
  Matrix.diagonal (fun y => if ∃ x, f x = y then 1 else 0)

theorem push_one_corner (f : X → Y) (hf : Function.Injective f) :
    push f 1 = imageProjection f := by
  ext y z
  rw [push_one_entry]
  by_cases h : y = z
  · subst z
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x,hx⟩ := hy
      have hs : Finset.univ.filter (fun a => f a = y) = {x} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ha => hf (ha.trans hx.symm), fun ha => ha ▸ hx⟩
      have hex : ∃ a, f a = y := ⟨x, hx⟩
      simp [imageProjection, hs, hex]
    · have hs : Finset.univ.filter (fun a => f a = y) = ∅ := by
        ext a; simp; exact fun ha => hy ⟨a,ha⟩
      simp [imageProjection, hs, hy]
  · simp [imageProjection, Matrix.diagonal, h]

end
end SurrogatePackaging.MatrixSupport
