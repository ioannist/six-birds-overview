import SixBirdsSAU.Domain.PolynomialJets
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.AdjoinRoot

namespace SixBirdsSAU.Domain.PolynomialJets

open Polynomial TrivSqZeroExt

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

def squareZeroLift (η : A) (squareZero : η * η = 0) : DualNumber k →ₐ[k] A :=
  DualNumber.lift ⟨(Algebra.ofId k A, η), squareZero,
    fun a => show η * algebraMap k A a = algebraMap k A a * η from mul_comm _ _⟩

theorem squareZeroLift_sends_epsilon (η : A) (squareZero : η * η = 0) :
    squareZeroLift (k := k) η squareZero DualNumber.eps = η := by
  simp [squareZeroLift]

theorem squareZeroLift_unique (η : A) (squareZero : η * η = 0)
    (f : DualNumber k →ₐ[k] A) (sendsEpsilon : f DualNumber.eps = η) :
    f = squareZeroLift η squareZero := by
  apply DualNumber.algHom_ext
  rw [sendsEpsilon, squareZeroLift_sends_epsilon]

theorem squareZeroLift_injective (η : A) (squareZero : η * η = 0) (nonzero : η ≠ 0) :
    Function.Injective (squareZeroLift (k := k) η squareZero) := by
  have zeroOnly : ∀ z : DualNumber k, squareZeroLift η squareZero z = 0 → z = 0 := by
    intro z hz
    change algebraMap k A z.fst + algebraMap k A z.snd * η = 0 at hz
    have multiplied := congrArg (fun t : A => t * η) hz
    have first : z.fst • η = 0 := by
      simpa [add_mul, mul_assoc, squareZero, Algebra.smul_def] using multiplied
    have aZero : z.fst = 0 := (smul_eq_zero.mp first).resolve_right nonzero
    have second : z.snd • η = 0 := by
      simpa [aZero, Algebra.smul_def] using hz
    have bZero : z.snd = 0 := (smul_eq_zero.mp second).resolve_right nonzero
    exact TrivSqZeroExt.ext aZero bZero
  intro x y same
  apply sub_eq_zero.mp
  apply zeroOnly
  rw [map_sub, same, sub_self]

theorem squareZeroLift_range (η : A) (squareZero : η * η = 0) :
    (squareZeroLift (k := k) η squareZero).range = Algebra.adjoin k {η} := by
  simp [squareZeroLift, DualNumber.range_lift, Algebra.range_ofId]

/-- The generated subalgebra, rather than the whole ambient algebra, is forced. -/
noncomputable def generatedSquareZeroEquiv (η : A) (squareZero : η * η = 0)
    (nonzero : η ≠ 0) : DualNumber k ≃ₐ[k] Algebra.adjoin k {η} :=
  (AlgEquiv.ofInjective (squareZeroLift η squareZero)
    (squareZeroLift_injective η squareZero nonzero)).trans
    (Subalgebra.equivOfEq _ _ (squareZeroLift_range η squareZero))

theorem minimal_square_zero_package (η : A) (squareZero : η ^ 2 = 0) (nonzero : η ≠ 0) :
    Nonempty (DualNumber k ≃ₐ[k] Algebra.adjoin k {η}) := by
  have sq : η * η = 0 := by simpa only [pow_two] using squareZero
  exact ⟨generatedSquareZeroEquiv η sq nonzero⟩

theorem initial_square_zero_package (η : A) (squareZero : η ^ 2 = 0) :
    ∃! f : DualNumber k →ₐ[k] A, f DualNumber.eps = η := by
  have sq : η * η = 0 := by simpa only [pow_two] using squareZero
  exact ⟨squareZeroLift η sq, squareZeroLift_sends_epsilon η sq,
    fun f hf => squareZeroLift_unique η sq f hf⟩

def quotientToDual : AdjoinRoot (Polynomial.X ^ 2 : k[X]) →ₐ[k] DualNumber k :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2) (Algebra.ofId k (DualNumber k)) DualNumber.eps
    (by simp [pow_two])

theorem quotient_root_square_zero :
    (AdjoinRoot.root (Polynomial.X ^ 2 : k[X])) * AdjoinRoot.root (Polynomial.X ^ 2) = 0 := by
  have h := AdjoinRoot.aeval_algHom_eq_zero (Polynomial.X ^ 2 : k[X])
    (AlgHom.id k (AdjoinRoot (Polynomial.X ^ 2 : k[X])))
  simpa only [AlgHom.id_apply, map_pow, Polynomial.aeval_X, pow_two, map_mul] using h

noncomputable def dualToQuotient : DualNumber k →ₐ[k] AdjoinRoot (Polynomial.X ^ 2 : k[X]) :=
  squareZeroLift (AdjoinRoot.root (Polynomial.X ^ 2)) quotient_root_square_zero

/-- Connect the square-zero implementation to the source polynomial quotient. -/
noncomputable def dualNumberQuotientEquiv : AdjoinRoot (Polynomial.X ^ 2 : k[X]) ≃ₐ[k] DualNumber k :=
  AlgEquiv.ofAlgHom quotientToDual dualToQuotient (by
    apply DualNumber.algHom_ext
    simp [dualToQuotient, quotientToDual, squareZeroLift_sends_epsilon]) (by
    apply AdjoinRoot.algHom_ext
    simp [dualToQuotient, quotientToDual, squareZeroLift_sends_epsilon])

end SixBirdsSAU.Domain.PolynomialJets
