import SPT.PackagingEquiv
import SPT.MemoryCompilation

namespace SPT

universe u v w t
variable {A : Type u} {Z₁ : Type v} {Z₂ : Type w} {B : Type t}

/-- Canonical empirical return form. Actual compilers derive this form from
    their R/Q/U constructions; it is not assumed as a universal realizability
    theorem for arbitrary target packages. -/
def canonicalPackage [Fintype A] (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ)
    (E : Matrix A A ℝ) : Matrix Z₁ Z₁ ℝ := Q * E * C

/-- Read out the shared source and encode it in the other presentation. -/
def comparisonKernel [Fintype A] (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₂ ℝ) :
    Matrix Z₁ Z₂ ℝ := Q * C

theorem canonicalPackage_stochastic [Fintype A] [Fintype Z₁]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ) (E : Matrix A A ℝ)
    (hQ : Stochastic Q) (hC : Stochastic C) (hE : Stochastic E) :
    Stochastic (canonicalPackage Q C E) := stochastic_mul (stochastic_mul hQ hE) hC

theorem comparisonKernel_stochastic [Fintype A] [Fintype Z₂]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₂ ℝ) (hQ : Stochastic Q) (hC : Stochastic C) :
    Stochastic (comparisonKernel Q C) := stochastic_mul hQ hC

theorem canonicalPackage_readout [Fintype A] [Fintype Z₁] [DecidableEq A]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ) (E : Matrix A A ℝ)
    (hsection : C * Q = 1) : canonicalPackage Q C E * Q = Q * E := by
  calc
    _ = (Q * E) * (C * Q) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [hsection, Matrix.mul_one]

theorem canonicalPackage_encode [Fintype A] [Fintype Z₁] [DecidableEq A]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ) (E : Matrix A A ℝ)
    (hsection : C * Q = 1) : C * canonicalPackage Q C E = E * C := by
  calc
    _ = (C * Q) * (E * C) := by simp only [canonicalPackage, Matrix.mul_assoc]
    _ = _ := by rw [hsection, Matrix.one_mul]

theorem comparisonKernel_readout [Fintype A] [Fintype Z₂] [DecidableEq A]
    (Q₁ : Matrix Z₁ A ℝ) (Q₂ : Matrix Z₂ A ℝ) (C₂ : Matrix A Z₂ ℝ)
    (hsection : C₂ * Q₂ = 1) : comparisonKernel Q₁ C₂ * Q₂ = Q₁ := by
  rw [comparisonKernel, Matrix.mul_assoc, hsection, Matrix.mul_one]

/-- Comparison maps commute with the WHOLE packaged-law operators. Matching
    source matrices, not merely matching names of prototype conventions, matter. -/
theorem comparisonKernel_package_commutes [Fintype A] [Fintype Z₁] [Fintype Z₂]
    [DecidableEq A] (Q₁ : Matrix Z₁ A ℝ) (C₁ : Matrix A Z₁ ℝ)
    (Q₂ : Matrix Z₂ A ℝ) (C₂ : Matrix A Z₂ ℝ) (E : Matrix A A ℝ)
    (h₁ : C₁ * Q₁ = 1) (h₂ : C₂ * Q₂ = 1) :
    canonicalPackage Q₁ C₁ E * comparisonKernel Q₁ C₂ =
      comparisonKernel Q₁ C₂ * canonicalPackage Q₂ C₂ E := by
  calc
    _ = (canonicalPackage Q₁ C₁ E * Q₁) * C₂ := by rw [comparisonKernel, Matrix.mul_assoc]
    _ = Q₁ * E * C₂ := by rw [canonicalPackage_readout Q₁ C₁ E h₁]
    _ = Q₁ * (C₂ * canonicalPackage Q₂ C₂ E) := by
      rw [canonicalPackage_encode Q₂ C₂ E h₂, Matrix.mul_assoc]
    _ = _ := by rw [comparisonKernel, Matrix.mul_assoc]

/-- The composite is canonicalization, not identity on the hidden carrier. -/
theorem comparisonKernel_composite [Fintype A] [Fintype Z₂] [DecidableEq A]
    (Q₁ : Matrix Z₁ A ℝ) (C₁ : Matrix A Z₁ ℝ)
    (Q₂ : Matrix Z₂ A ℝ) (C₂ : Matrix A Z₂ ℝ) (h₂ : C₂ * Q₂ = 1) :
    comparisonKernel Q₁ C₂ * comparisonKernel Q₂ C₁ = Q₁ * C₁ := by
  calc
    _ = Q₁ * (C₂ * Q₂) * C₁ := by simp only [comparisonKernel, Matrix.mul_assoc]
    _ = _ := by rw [h₂, Matrix.mul_one]

theorem canonicalIdentity_absorbs_package [Fintype A] [Fintype Z₁] [DecidableEq A]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ) (E : Matrix A A ℝ) (h : C * Q = 1) :
    (Q * C) * canonicalPackage Q C E = canonicalPackage Q C E := by
  calc
    _ = Q * (C * Q) * E * C := by simp only [canonicalPackage, Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; rfl

theorem canonicalPackage_absorbs_identity [Fintype A] [Fintype Z₁] [DecidableEq A]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ) (E : Matrix A A ℝ) (h : C * Q = 1) :
    canonicalPackage Q C E * (Q * C) = canonicalPackage Q C E := by
  rw [← Matrix.mul_assoc, canonicalPackage_readout Q C E h]
  rfl

theorem canonicalPackage_idempotent [Fintype A] [Fintype Z₁] [DecidableEq A]
    (Q : Matrix Z₁ A ℝ) (C : Matrix A Z₁ ℝ) (E : Matrix A A ℝ)
    (h : C * Q = 1) (hid : E * E = E) :
    canonicalPackage Q C E * canonicalPackage Q C E = canonicalPackage Q C E := by
  calc
    _ = Q * E * (C * Q) * E * C := by simp only [canonicalPackage, Matrix.mul_assoc]
    _ = Q * (E * E) * C := by rw [h, Matrix.mul_one, Matrix.mul_assoc Q E E]
    _ = _ := by rw [hid]; rfl

/-- Actual finite stochastic probability laws, rather than unrestricted signed
    arrays. A Unit-indexed matrix has exactly one normalized nonnegative row. -/
def FiniteLaw (Z : Type*) [Fintype Z] := {μ : Matrix Unit Z ℝ // Stochastic μ}

def stochasticLawMap [Fintype Z₁] [Fintype Z₂] (M : Matrix Z₁ Z₂ ℝ) (hM : Stochastic M)
    (μ : FiniteLaw Z₁) : FiniteLaw Z₂ := ⟨μ.val * M, stochastic_mul μ.property hM⟩

/-- Equality of actual matrices gives equality of their maps on probability
    laws, independent of the stochasticity proof used to construct the map. -/
theorem stochasticLawMap_congr [Fintype Z₁] [Fintype Z₂]
    (M N : Matrix Z₁ Z₂ ℝ) (hM : Stochastic M) (hN : Stochastic N) (h : M = N) :
    stochasticLawMap M hM = stochasticLawMap N hN := by
  subst N
  rfl

/-- Matrix commutation lands the paper's actual function-level morphism on
    probability-law carriers. It is not just a coefficient traceability record. -/
theorem stochasticLawMap_packagingRespecting [Fintype Z₁] [Fintype Z₂]
    (E₁ : Matrix Z₁ Z₁ ℝ) (E₂ : Matrix Z₂ Z₂ ℝ) (H : Matrix Z₁ Z₂ ℝ)
    (hE₁ : Stochastic E₁) (hE₂ : Stochastic E₂) (hH : Stochastic H)
    (hcomm : E₁ * H = H * E₂) :
    PackagingRespecting (stochasticLawMap E₁ hE₁) (stochasticLawMap E₂ hE₂)
      (stochasticLawMap H hH) := by
  intro μ
  apply Subtype.ext
  change (μ.val * E₁) * H = (μ.val * H) * E₂
  rw [Matrix.mul_assoc, hcomm, Matrix.mul_assoc]

theorem stochasticLawMap_idempotent [Fintype Z₁] (E : Matrix Z₁ Z₁ ℝ)
    (hE : Stochastic E) (hid : E * E = E) : Idempotent (stochasticLawMap E hE) := by
  intro μ
  apply Subtype.ext
  change (μ.val * E) * E = μ.val * E
  rw [Matrix.mul_assoc, hid]

/-- Equivalence reflection follows from a commuting inverse UP TO packaging;
    full carrier injectivity would incorrectly forbid hidden-register erasure. -/
theorem packagingRespecting_reflects_up_to_package {α β : Type*}
    (e : α → α) (e' : β → β) (h : α → β) (k : β → α)
    (hh : PackagingRespecting e e' h) (hk : PackagingRespecting e' e k)
    (hkh : ∀ x, PackEq e (k (h x)) x) (x y : α) :
    PackEq e x y ↔ PackEq e' (h x) (h y) := by
  constructor
  · exact packagingRespecting_preserves hh
  · intro hxy
    exact (hkh x).symm.trans ((packagingRespecting_preserves hk hxy).trans (hkh y))

/-- Construct the actual inverse quotient maps from commuting morphisms whose
    composites are equal up to the declared package equivalence. Injectivity
    of the maps on the full hidden-state/law carriers is not needed. -/
theorem packagingRespecting_mutual_quotients {α β : Type*}
    (e : α → α) (e' : β → β) (h : α → β) (k : β → α)
    (hh : PackagingRespecting e e' h) (hk : PackagingRespecting e' e k)
    (hkh : ∀ x, PackEq e (k (h x)) x) (hhk : ∀ y, PackEq e' (h (k y)) y) :
    ∃ q : Quotient (packSetoid e) ≃ Quotient (packSetoid e'),
      (∀ x, q (Quotient.mk (packSetoid e) x) = Quotient.mk (packSetoid e') (h x)) ∧
      (∀ y, q.symm (Quotient.mk (packSetoid e') y) = Quotient.mk (packSetoid e) (k y)) := by
  let q : Quotient (packSetoid e) ≃ Quotient (packSetoid e') := {
    toFun := Quotient.map h (fun _ _ hxy => packagingRespecting_preserves hh hxy)
    invFun := Quotient.map k (fun _ _ hxy => packagingRespecting_preserves hk hxy)
    left_inv := by
      intro x
      refine Quotient.inductionOn x ?_
      intro a
      exact Quotient.sound (hkh a)
    right_inv := by
      intro y
      refine Quotient.inductionOn y ?_
      intro b
      exact Quotient.sound (hhk b)
  }
  exact ⟨q, fun _ => rfl, fun _ => rfl⟩

/-- Probability-law packaging quotients are genuinely equivalent. Both maps
    and their effects on quotient representatives are constructed explicitly.
    These are common-source canonical package forms; compiler wrappers must
    still derive those forms from their actual empirical R Q U operators. -/
theorem canonicalPackage_probability_quotients [Fintype A] [Fintype Z₁] [Fintype Z₂]
    [DecidableEq A] (Q₁ : Matrix Z₁ A ℝ) (C₁ : Matrix A Z₁ ℝ)
    (Q₂ : Matrix Z₂ A ℝ) (C₂ : Matrix A Z₂ ℝ) (E : Matrix A A ℝ)
    (hQ₁ : Stochastic Q₁) (hC₁ : Stochastic C₁) (hQ₂ : Stochastic Q₂) (hC₂ : Stochastic C₂)
    (hE : Stochastic E) (h₁ : C₁ * Q₁ = 1) (h₂ : C₂ * Q₂ = 1) :
    ∃ q : Quotient (packSetoid (stochasticLawMap (canonicalPackage Q₁ C₁ E)
        (canonicalPackage_stochastic Q₁ C₁ E hQ₁ hC₁ hE))) ≃
      Quotient (packSetoid (stochasticLawMap (canonicalPackage Q₂ C₂ E)
        (canonicalPackage_stochastic Q₂ C₂ E hQ₂ hC₂ hE))),
      (∀ μ, q (Quotient.mk _ μ) = Quotient.mk _
        (stochasticLawMap (comparisonKernel Q₁ C₂) (comparisonKernel_stochastic Q₁ C₂ hQ₁ hC₂) μ)) ∧
      (∀ ν, q.symm (Quotient.mk _ ν) = Quotient.mk _
        (stochasticLawMap (comparisonKernel Q₂ C₁) (comparisonKernel_stochastic Q₂ C₁ hQ₂ hC₁) ν)) := by
  apply packagingRespecting_mutual_quotients
  · exact stochasticLawMap_packagingRespecting _ _ _ _ _ _
      (comparisonKernel_package_commutes Q₁ C₁ Q₂ C₂ E h₁ h₂)
  · exact stochasticLawMap_packagingRespecting _ _ _ _ _ _
      (comparisonKernel_package_commutes Q₂ C₂ Q₁ C₁ E h₂ h₁)
  · intro μ
    apply Subtype.ext
    change ((μ.val * comparisonKernel Q₁ C₂) * comparisonKernel Q₂ C₁) *
      canonicalPackage Q₁ C₁ E = μ.val * canonicalPackage Q₁ C₁ E
    rw [Matrix.mul_assoc μ.val, comparisonKernel_composite Q₁ C₁ Q₂ C₂ h₂,
      Matrix.mul_assoc, canonicalIdentity_absorbs_package Q₁ C₁ E h₁]
  · intro ν
    apply Subtype.ext
    change ((ν.val * comparisonKernel Q₂ C₁) * comparisonKernel Q₁ C₂) *
      canonicalPackage Q₂ C₂ E = ν.val * canonicalPackage Q₂ C₂ E
    rw [Matrix.mul_assoc ν.val, comparisonKernel_composite Q₂ C₂ Q₁ C₁ h₁,
      Matrix.mul_assoc, canonicalIdentity_absorbs_package Q₂ C₂ E h₂]

/-- Every operator word transports between the two presentations after the
    SECOND target's identity canonicalization. Dynamics need not commute with
    comparison on full hidden states, so that last package cannot be dropped. -/
theorem comparisonKernel_word_return {O : Type*}
    [Fintype A] [Fintype Z₁] [Fintype Z₂] [DecidableEq A] [DecidableEq Z₁] [DecidableEq Z₂]
    (Q₁ : Matrix Z₁ A ℝ)
    (Q₂ : Matrix Z₂ A ℝ) (C₂ : Matrix A Z₂ ℝ) (h₂ : C₂ * Q₂ = 1)
    (src : O → Matrix A A ℝ) (tgt₁ : O → Matrix Z₁ Z₁ ℝ) (tgt₂ : O → Matrix Z₂ Z₂ ℝ)
    (hg₁ : ∀ o, tgt₁ o * Q₁ = Q₁ * src o) (hg₂ : ∀ o, tgt₂ o * Q₂ = Q₂ * src o)
    (word : List O) :
    (word.map tgt₁).prod * comparisonKernel Q₁ C₂ =
      comparisonKernel Q₁ C₂ * (word.map tgt₂).prod * (Q₂ * C₂) := by
  have hw₁ := operator_word_intertwines Q₁ src tgt₁ hg₁ word
  have hw₂ := operator_word_intertwines Q₂ src tgt₂ hg₂ word
  calc
    _ = Q₁ * (word.map src).prod * C₂ := by
      rw [comparisonKernel, ← Matrix.mul_assoc, hw₁]
    _ = Q₁ * (C₂ * Q₂) * (word.map src).prod * C₂ := by rw [h₂, Matrix.mul_one]
    _ = Q₁ * C₂ * ((word.map tgt₂).prod * Q₂) * C₂ := by
      rw [hw₂]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [comparisonKernel, Matrix.mul_assoc]

end SPT
