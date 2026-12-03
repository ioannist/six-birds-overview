import LessMore.Algebra.Terms
import LessMore.Algebra.Congruence

/-!
# LessMore.Algebra.QuotientLaws

Quotient algebras are represented extensionally by surjective homomorphisms.
This avoids committing the public theorem surface to one quotient data
structure while retaining the canonical collapse map induced by kernel
inclusion.  Ordinary congruence quotients are instances of this presentation.
-/

namespace LessMore.Algebra

universe u v w x y

/-- A quotient presentation of `SA`: a target algebra and a surjective
homomorphism onto it. -/
structure QuotientPresentation {Sg : Signature} {A : Type v} (SA : Alg Sg A)
    (Q : Type w) where
  alg : Alg Sg Q
  q : AlgHom SA alg
  surjective : Function.Surjective q

/-- Inclusion of the kernel congruences of two quotient presentations. -/
def QuotientPresentation.Refines
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂) : Prop :=
  (kernelCongruence P₁.q).Refines (kernelCongruence P₂.q)

/-- The canonical collapse from a finer quotient presentation to a coarser one.
It sends a quotient class to the coarser class of any source representative. -/
noncomputable def quotientCollapse
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂)
    (href : P₁.Refines P₂) : Q₁ → Q₂ :=
  fun y => P₂.q (Classical.choose (P₁.surjective y))

/-- The canonical collapse commutes with the two source quotient maps. -/
theorem quotientCollapse_on_source
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂)
    (href : P₁.Refines P₂) (a : A) :
    quotientCollapse P₁ P₂ href (P₁.q a) = P₂.q a := by
  unfold quotientCollapse
  exact href _ _ (Classical.choose_spec (P₁.surjective (P₁.q a)))

/-- The canonical collapse is an algebra homomorphism. -/
noncomputable def quotientCollapseHom
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂)
    (href : P₁.Refines P₂) : AlgHom P₁.alg P₂.alg where
  toFun := quotientCollapse P₁ P₂ href
  map_op := by
    intro o xs
    let reps : Fin (Sg.arity o) → A :=
      fun i => Classical.choose (P₁.surjective (xs i))
    have hreps : ∀ i, P₁.q (reps i) = xs i := by
      intro i
      exact Classical.choose_spec (P₁.surjective (xs i))
    have hxs : (fun i => P₁.q (reps i)) = xs := by
      funext i
      exact hreps i
    calc
      quotientCollapse P₁ P₂ href (P₁.alg.interp o xs) =
          quotientCollapse P₁ P₂ href
            (P₁.alg.interp o (fun i => P₁.q (reps i))) := by
        rw [hxs]
      _ = quotientCollapse P₁ P₂ href (P₁.q (SA.interp o reps)) := by
        rw [P₁.q.map_op o reps]
      _ = P₂.q (SA.interp o reps) := quotientCollapse_on_source P₁ P₂ href _
      _ = P₂.alg.interp o (fun i => P₂.q (reps i)) := P₂.q.map_op o reps
      _ = P₂.alg.interp o (fun i => quotientCollapse P₁ P₂ href (xs i)) := by
        apply congrArg (P₂.alg.interp o)
        funext i
        calc
          P₂.q (reps i) = quotientCollapse P₁ P₂ href (P₁.q (reps i)) :=
            (quotientCollapse_on_source P₁ P₂ href (reps i)).symm
          _ = quotientCollapse P₁ P₂ href (xs i) :=
            congrArg (quotientCollapse P₁ P₂ href) (hreps i)

/-- The canonical collapse is surjective. -/
theorem quotientCollapse_surjective
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂)
    (href : P₁.Refines P₂) :
    Function.Surjective (quotientCollapse P₁ P₂ href) := by
  intro y
  rcases P₂.surjective y with ⟨a, ha⟩
  refine ⟨P₁.q a, ?_⟩
  calc
    quotientCollapse P₁ P₂ href (P₁.q a) = P₂.q a :=
      quotientCollapse_on_source P₁ P₂ href a
    _ = y := ha

/-- Uniqueness of the canonical collapse among homomorphisms commuting with the
source quotient maps. -/
theorem quotientCollapse_unique
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂)
    (href : P₁.Refines P₂)
    (c : AlgHom P₁.alg P₂.alg)
    (htriangle : ∀ a : A, c (P₁.q a) = P₂.q a) :
    c = quotientCollapseHom P₁ P₂ href := by
  apply AlgHom.ext
  funext y
  rcases P₁.surjective y with ⟨a, ha⟩
  calc
    c y = c (P₁.q a) := by rw [ha]
    _ = P₂.q a := htriangle a
    _ = quotientCollapse P₁ P₂ href (P₁.q a) :=
      (quotientCollapse_on_source P₁ P₂ href a).symm
    _ = quotientCollapse P₁ P₂ href y := by rw [ha]

/-- LDML-T5: equations valid in a finer quotient remain valid in every coarser
quotient presentation whose kernel contains the finer kernel. -/
theorem quotient_equational_law_monotone
    {Sg : Signature} {V : Type y} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A}
    (P₁ : QuotientPresentation SA Q₁)
    (P₂ : QuotientPresentation SA Q₂)
    (href : P₁.Refines P₂)
    (e : Equation Sg V) :
    e.Holds P₁.alg → e.Holds P₂.alg := by
  exact equation_holds_of_surjective_hom
    (quotientCollapseHom P₁ P₂ href)
    (quotientCollapse_surjective P₁ P₂ href)
    e

end LessMore.Algebra

namespace LessMore.Algebra

universe u v w x y

/-- A quotient presentation whose kernel is exactly the declared congruence.
This is the public interface used to state the `A/C → A/D` theorem without
committing clients to a particular quotient implementation. -/
structure CongruenceQuotient
    {Sg : Signature} {A : Type v} (SA : Alg Sg A)
    (C : Congruence SA) (Q : Type w)
    extends QuotientPresentation SA Q where
  kernel_exact : ∀ a b : A, q a = q b ↔ C.rel a b

/-- Inclusion of declared congruences induces inclusion of the kernels of their
quotient presentations. -/
theorem congruenceQuotient_refines
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A} {C D : Congruence SA}
    (PC : CongruenceQuotient SA C Q₁)
    (PD : CongruenceQuotient SA D Q₂)
    (hCD : C.Refines D) :
    PC.toQuotientPresentation.Refines PD.toQuotientPresentation := by
  intro a b hab
  exact (PD.kernel_exact a b).2 (hCD a b ((PC.kernel_exact a b).1 hab))

/-- The canonical surjective homomorphism `A/C → A/D` induced by `C ⊆ D`. -/
noncomputable def congruenceQuotientCollapseHom
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A} {C D : Congruence SA}
    (PC : CongruenceQuotient SA C Q₁)
    (PD : CongruenceQuotient SA D Q₂)
    (hCD : C.Refines D) : AlgHom PC.alg PD.alg :=
  quotientCollapseHom PC.toQuotientPresentation PD.toQuotientPresentation
    (congruenceQuotient_refines PC PD hCD)

/-- The congruence-induced collapse is surjective. -/
theorem congruenceQuotientCollapse_surjective
    {Sg : Signature} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A} {C D : Congruence SA}
    (PC : CongruenceQuotient SA C Q₁)
    (PD : CongruenceQuotient SA D Q₂)
    (hCD : C.Refines D) :
    Function.Surjective (congruenceQuotientCollapseHom PC PD hCD) := by
  exact quotientCollapse_surjective
    PC.toQuotientPresentation PD.toQuotientPresentation
    (congruenceQuotient_refines PC PD hCD)

/-- LDML-T5 in its frozen congruence form: if `C ⊆ D`, every equation valid in
`A/C` is valid in `A/D`. -/
theorem congruence_quotient_equational_law_monotone
    {Sg : Signature} {V : Type y} {A : Type v} {Q₁ : Type w} {Q₂ : Type x}
    {SA : Alg Sg A} {C D : Congruence SA}
    (PC : CongruenceQuotient SA C Q₁)
    (PD : CongruenceQuotient SA D Q₂)
    (hCD : C.Refines D) (e : Equation Sg V) :
    e.Holds PC.alg → e.Holds PD.alg := by
  exact equation_holds_of_surjective_hom
    (congruenceQuotientCollapseHom PC PD hCD)
    (congruenceQuotientCollapse_surjective PC PD hCD)
    e

end LessMore.Algebra
