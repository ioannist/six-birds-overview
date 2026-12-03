import SPT.DeterministicCompilation
import SPT.MarkovPath

namespace SPT

universe u v
variable {A : Type u}

/-- Current state and previous current state. The lift does not require the
    stronger canonical-point commuting law ruled out by CompilationBoundary. -/
def memoryReadout : A × A → A := Prod.fst

def memoryEncode (x : A) : A × A := (x, x)

def memoryKernel [DecidableEq A] (P : Matrix A A ℝ) : Matrix (A × A) (A × A) ℝ :=
  fun z z' => P z.1 z'.1 * (if z.1 = z'.2 then 1 else 0)

theorem memoryEncode_section (x : A) : memoryReadout (memoryEncode x) = x := rfl

theorem memoryEncode_injective : Function.Injective (memoryEncode (A := A)) := by
  intro x y h
  exact congrArg Prod.fst h

theorem memory_lens_factorization_iff {B C : Type*}
    (fine : A → B) (coarse : A → C) (g : B → C) :
    coarse = g ∘ fine ↔ coarse ∘ memoryReadout = g ∘ (fine ∘ memoryReadout) := by
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext a
    exact congrFun h (memoryEncode a)

theorem memoryEncode_readout_matrix [Fintype A] [DecidableEq A] :
    lensMatrix (memoryEncode (A := A)) * lensMatrix (memoryReadout (A := A)) =
      (1 : Matrix A A ℝ) := by
  rw [lensMatrix_comp]
  ext x y
  simp [lensMatrix, memoryReadout, memoryEncode, Matrix.one_apply]

theorem memoryKernel_sum_memory [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (z : A × A) (y : A) :
    (∑ n, memoryKernel P z (y,n)) = P z.1 y := by
  simp [memoryKernel]

theorem memoryKernel_stochastic [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) : Stochastic (memoryKernel P) := by
  constructor
  · intro z z'
    apply mul_nonneg (hP.1 _ _)
    split_ifs <;> norm_num
  · intro z
    rw [Fintype.sum_prod_type]
    simp_rw [memoryKernel_sum_memory]
    exact hP.2 z.1

/-- Strong lumpability at every target state, not just initialized encodings. -/
theorem memoryKernel_readout [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) :
    memoryKernel P * lensMatrix memoryReadout = lensMatrix memoryReadout * P := by
  ext z y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, memoryKernel, lensMatrix, memoryReadout]
  simp

/-- Every source exact deterministic package gets its own memory lens, with
    actual fixed points as labels and canonical diagonal-point prototypes. -/
def memoryPackageLens {e : A → A} (he : Idempotent e) : A × A → Fix e :=
  fun z => r he z.2

def memoryPackagePrototype {e : A → A} : Fix e → A × A :=
  fun q => memoryEncode (i q)

theorem memoryPackagePrototype_section {e : A → A} (he : Idempotent e) (q : Fix e) :
    memoryPackageLens he (memoryPackagePrototype q) = q := by
  apply Subtype.ext
  exact q.property

theorem memoryPackagePrototype_stochastic [Fintype A] [DecidableEq A] (e : A → A) :
    Stochastic (lensMatrix (memoryPackagePrototype (e := e))) := lensMatrix_stochastic _

theorem memoryPackagePrototype_support [DecidableEq A] {e : A → A}
    (he : Idempotent e) (q : Fix e) (z : A × A)
    (hne : memoryPackageLens he z ≠ q) : lensMatrix memoryPackagePrototype q z = 0 := by
  by_cases hz : memoryPackagePrototype q = z
  · subst z
    exact False.elim (hne (memoryPackagePrototype_section he q))
  · simp [lensMatrix, hz]

/-- The single shared autonomous kernel compiles every admitted exact package at
    POSITIVE horizon one. The returned package is e of the initial current state,
    despite an intervening stochastic source step. -/
theorem memory_empirical_compilation [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) {e : A → A} (he : Idempotent e) :
    memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype =
      lensMatrix (fun z : A × A => memoryEncode (e z.1)) := by
  rw [Matrix.mul_assoc, lensMatrix_comp]
  ext z z'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, memoryKernel, lensMatrix,
    Function.comp_apply, memoryPackageLens, memoryPackagePrototype, i, r]
  simp
  have hinner (y : A) : (∑ n, if memoryEncode (e n) = z' then
      if z.1 = n then P z.1 y else 0 else 0) =
        if memoryEncode (e z.1) = z' then P z.1 y else 0 := by
    rw [Finset.sum_eq_single z.1]
    · simp
    · intro n _ hn
      simp [Ne.symm hn]
    · simp
  simp_rw [hinner]
  by_cases h : memoryEncode (e z.1) = z'
  · simp [h, hP.2]
  · simp [h]

/-- The compiled operator is EXACTLY idempotent on the whole target carrier. -/
theorem memory_empirical_idempotent [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) {e : A → A} (he : Idempotent e) :
    let E := memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype
    E * E = E := by
  dsimp only
  rw [memory_empirical_compilation P hP he, lensMatrix_comp]
  congr 1
  funext z
  simp only [Function.comp_apply, memoryEncode, Prod.mk.injEq, and_self]
  exact he z.1

/-- Identity source packaging compiles to canonicalization of hidden memory.
    This provides an actual empirical package for the target quotient, at tau=1. -/
theorem memory_identity_empirical [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) :
    memoryKernel P * lensMatrix (memoryPackageLens (e := id) (fun _ => rfl)) *
      lensMatrix (memoryPackagePrototype (e := id)) =
        lensMatrix memoryReadout * lensMatrix memoryEncode := by
  rw [memory_empirical_compilation P hP, lensMatrix_comp]
  rfl

theorem memory_package_readout [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) {e : A → A} (he : Idempotent e) :
    (memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype) *
      lensMatrix memoryReadout = lensMatrix memoryReadout * lensMatrix e := by
  rw [memory_empirical_compilation P hP he, lensMatrix_comp, lensMatrix_comp]
  rfl

theorem memory_package_canonical_return [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) {e : A → A} (he : Idempotent e) :
    lensMatrix memoryEncode *
      (memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype) =
        lensMatrix e * lensMatrix memoryEncode := by
  rw [memory_empirical_compilation P hP he, lensMatrix_comp, lensMatrix_comp]
  rfl

/-- The canonical encoding reflects full row equality after packaging. -/
theorem memory_package_reflection [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) {e : A → A} (he : Idempotent e) (x y : A) :
    SameRow (memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype)
      (memoryEncode x) (memoryEncode y) ↔ e x = e y := by
  rw [memory_empirical_compilation P hP he, sameRow_lensMatrix_iff]
  exact memoryEncode_injective.eq_iff

/-- Encoding reflects equality of arbitrary laws, including distribution rows.
    Reading the current coordinate is a left inverse of canonical encoding. -/
theorem memory_encoded_law_equality {B : Type*} [Fintype A] [DecidableEq A]
    (μ ν : Matrix B A ℝ) :
    μ * lensMatrix memoryEncode = ν * lensMatrix memoryEncode ↔ μ = ν := by
  constructor
  · intro h
    have hh := congrArg (fun M => M * lensMatrix memoryReadout) h
    simpa only [Matrix.mul_assoc, memoryEncode_readout_matrix, Matrix.mul_one] using hh
  · intro h
    rw [h]

/-- Full law-level packaging equivalence is preserved AND reflected. This is
    stronger than comparing two point-state rows. -/
theorem memory_package_law_reflection {B : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) {e : A → A} (he : Idempotent e)
    (μ ν : Matrix B A ℝ) :
    (μ * lensMatrix memoryEncode) *
      (memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype) =
    (ν * lensMatrix memoryEncode) *
      (memoryKernel P * lensMatrix (memoryPackageLens he) * lensMatrix memoryPackagePrototype) ↔
        μ * lensMatrix e = ν * lensMatrix e := by
  have hc := memory_package_canonical_return P hP he
  simp only [Matrix.mul_assoc] at hc ⊢
  rw [hc]
  simpa only [Matrix.mul_assoc] using
    memory_encoded_law_equality (μ * lensMatrix e) (ν * lensMatrix e)

/-- Intertwining each generator supplies composition for every finite operator
    word; it is not a one-shot package result detached from later operations. -/
theorem operator_word_intertwines {S Z O : Type*}
    [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Z]
    (Q : Matrix Z S ℝ) (src : O → Matrix S S ℝ) (tgt : O → Matrix Z Z ℝ)
    (h : ∀ o, tgt o * Q = Q * src o) (word : List O) :
    (word.map tgt).prod * Q = Q * (word.map src).prod := by
  induction word with
  | nil => simp
  | cons o word ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- None is source evolution; Some j is an admitted exact source package. -/
def memorySourceGenerator {I : Type*} [DecidableEq A]
    (P : Matrix A A ℝ) (packages : I → A → A) : Option I → Matrix A A ℝ
  | none => P
  | some j => lensMatrix (packages j)

def memoryTargetGenerator {I : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (packages : I → A → A) (he : ∀ j, Idempotent (packages j)) :
    Option I → Matrix (A × A) (A × A) ℝ
  | none => memoryKernel P
  | some j => memoryKernel P * lensMatrix (memoryPackageLens (he j)) * lensMatrix memoryPackagePrototype

theorem memory_words_simulate {I : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) (packages : I → A → A)
    (he : ∀ j, Idempotent (packages j)) (word : List (Option I)) :
    (word.map (memoryTargetGenerator P packages he)).prod * lensMatrix memoryReadout =
      lensMatrix memoryReadout * (word.map (memorySourceGenerator P packages)).prod := by
  apply operator_word_intertwines
  intro op
  cases op with
  | none => exact memoryKernel_readout P
  | some j => exact memory_package_readout P hP (he j)

/-- The inverse return is a genuine mutual simulation UP TO the compiled
    identity package: readout/encoding split the target package, and every
    operator word returns to the canonical encoding after that package. -/
theorem memory_words_canonical_return {I : Type*} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P) (packages : I → A → A)
    (he : ∀ j, Idempotent (packages j)) (word : List (Option I)) :
    lensMatrix memoryEncode * (word.map (memoryTargetGenerator P packages he)).prod *
      (memoryKernel P * lensMatrix (memoryPackageLens (e := id) (fun _ => rfl)) *
        lensMatrix (memoryPackagePrototype (e := id))) =
    (word.map (memorySourceGenerator P packages)).prod * lensMatrix memoryEncode := by
  rw [memory_identity_empirical P hP]
  calc
    lensMatrix memoryEncode * (word.map (memoryTargetGenerator P packages he)).prod *
        (lensMatrix memoryReadout * lensMatrix memoryEncode) =
      (lensMatrix memoryEncode *
        ((word.map (memoryTargetGenerator P packages he)).prod * lensMatrix memoryReadout)) *
          lensMatrix memoryEncode := by simp only [Matrix.mul_assoc]
    _ = (lensMatrix memoryEncode *
          (lensMatrix memoryReadout * (word.map (memorySourceGenerator P packages)).prod)) *
            lensMatrix memoryEncode := by rw [memory_words_simulate P hP packages he word]
    _ = (word.map (memorySourceGenerator P packages)).prod * lensMatrix memoryEncode := by
      rw [← Matrix.mul_assoc, memoryEncode_readout_matrix, Matrix.one_mul]

end SPT
