import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Transitivity
import SixBirdsSAU.Framework

namespace SixBirdsSAU.Domain.GaloisRoots

open Polynomial

variable {K : Type u} [Field K]

theorem no_base_root (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree) :
    ¬ ∃ a : K, p.eval a = 0 := by
  rintro ⟨a, root⟩
  exact irreducible.not_isRoot_of_natDegree_ne_one (by omega) root

theorem root_saturation (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree) :
    Framework.Sat (fun a : K => p.eval a = 0) := by
  intro a root
  exact no_base_root p irreducible degree ⟨a, root⟩

variable {L : Type v} [Field L] [Algebra K L]

theorem root_not_base (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α : L) (root : aeval α p = 0) : α ∉ Set.range (algebraMap K L) := by
  intro base
  exact irreducible.aeval_ne_zero_of_natDegree_ne_one (by omega) base root

variable {A : Type w} [CommRing A] [Algebra K A]

theorem universal_root_adjoining (p : K[X]) (r : A) (root : aeval r p = 0) :
    ∃! f : AdjoinRoot p →ₐ[K] A, f (AdjoinRoot.root p) = r := by
  refine ⟨AdjoinRoot.liftAlgHom p (Algebra.ofId K A) r root, ?_, ?_⟩
  · simp
  · intro f hf
    apply AdjoinRoot.algHom_ext
    simpa using hf

/-- The same universal property is the initial-object formulation used by the minimality sheet. -/
theorem initial_root_adjoining (p : K[X]) (r : A) (root : aeval r p = 0) :
    ∃! f : AdjoinRoot p →ₐ[K] A, f (AdjoinRoot.root p) = r := by
  obtain ⟨map, sendsRoot, unique⟩ := universal_root_adjoining p r root
  exact ⟨map, sendsRoot, unique⟩

theorem no_base_retract (p : K[X]) (irreducible : Irreducible p) (degree : 1 < p.natDegree)
    (α : A) (root : aeval α p = 0) : ¬ Nonempty (A →ₐ[K] K) := by
  rintro ⟨r⟩
  have h : aeval (r α) p = 0 := by
    rw [aeval_algHom_apply r, root, map_zero]
  exact no_base_root p irreducible degree ⟨r α, h⟩

theorem root_interface_strict (p : K[X]) (α β : L) (different : α ≠ β)
    (rootα : aeval α p = 0) (rootβ : aeval β p = 0) :
    Framework.Strict (fun _ : {x : L // aeval x p = 0} => p)
      (fun x => x.val) := by
  exact ⟨⟨α, rootα⟩, ⟨β, rootβ⟩, rfl, different⟩

theorem splitting_root_pair (p : K[X]) (separable : p.Separable) (degree : 1 < p.natDegree)
    (splits : (p.map (algebraMap K L)).Splits) :
    ∃ α β : L, α ≠ β ∧ aeval α p = 0 ∧ aeval β p = 0 := by
  classical
  have card : Fintype.card (p.rootSet L) = p.natDegree :=
    Polynomial.card_rootSet_eq_natDegree separable splits
  haveI : Nontrivial (p.rootSet L) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨α, β, different⟩ := exists_pair_ne (p.rootSet L)
  refine ⟨α.val, β.val, ?_, (mem_rootSet.mp α.property).2, (mem_rootSet.mp β.property).2⟩
  intro equal
  exact different (Subtype.ext equal)

theorem splitting_interface_strict (p : K[X]) (separable : p.Separable)
    (degree : 1 < p.natDegree) (splits : (p.map (algebraMap K L)).Splits) :
    Framework.Strict (fun _ : {x : L // aeval x p = 0} => p) (fun x => x.val) := by
  obtain ⟨α, β, different, rootα, rootβ⟩ := splitting_root_pair p separable degree splits
  exact root_interface_strict p α β different rootα rootβ

theorem fixed_field_audit [IsGalois K L] [FiniteDimensional K L] (x : L) :
    x ∈ Set.range (algebraMap K L) ↔ ∀ σ : L ≃ₐ[K] L, σ x = x := by
  constructor
  · rintro ⟨a, rfl⟩ σ
    exact σ.commutes a
  · intro fixed
    exact (IsGalois.mem_range_algebraMap_iff_fixed x).mpr fixed

theorem trace_norm_descend [IsGalois K L] [FiniteDimensional K L] (x : L) :
    (∑ σ : L ≃ₐ[K] L, σ x) ∈ Set.range (algebraMap K L) ∧
      (∏ σ : L ≃ₐ[K] L, σ x) ∈ Set.range (algebraMap K L) := by
  exact ⟨⟨Algebra.trace K L x, trace_eq_sum_automorphisms (K := K) x⟩,
    ⟨Algebra.norm K x, Algebra.norm_eq_prod_automorphisms K x⟩⟩

end SixBirdsSAU.Domain.GaloisRoots
