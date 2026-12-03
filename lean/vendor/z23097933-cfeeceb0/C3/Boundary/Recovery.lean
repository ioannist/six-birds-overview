import Mathlib
import LessMore.Factorization

/-! C3-T1: reached-image retention. P1 owns the generic factorization theorem.
C3 adds the constituent family, split certificate, and compression boundary. -/
namespace C3.Boundary
open SixBirdsIII

abbrev Recovers {S W V : Type} (q : S → W) (r : S → V) :=
  LessMore.FactorsThrough q r

structure SplitWitness {S W V : Type} (q : S → W) (r : S → V) where
  left : S
  right : S
  sameWhole : q left = q right
  distinctPart : r left ≠ r right

theorem C3_T1_recovery_iff {S W V : Type} (q : S → W) (r : S → V) :
    Recovers q r ↔ ∀ s t, q s = q t → r s = r t :=
  (LessMore.fiberConstant_iff_factorsThrough q r).symm

theorem C3_T1_split_obstructs {S W V : Type} {q : S → W} {r : S → V}
    (w : SplitWitness q r) : ¬ Recovers q r := by
  intro h
  exact w.distinctPart ((C3_T1_recovery_iff q r).mp h w.left w.right w.sameWhole)

theorem C3_T1_no_recovery_iff_split {S W V : Type} (q : S → W) (r : S → V) :
    ¬ Recovers q r ↔ Nonempty (SplitWitness q r) := by
  classical
  rw [C3_T1_recovery_iff]
  constructor
  · intro h
    push_neg at h
    obtain ⟨s,t,he,hn⟩ := h
    exact ⟨⟨s,t,he,hn⟩⟩
  · rintro ⟨w⟩ h
    exact w.distinctPart (h w.left w.right w.sameWhole)

theorem C3_T1_recovery_unique {S W V : Type} (q : S → W) (r : S → V)
    (d e : ImageOf q → V) (hd : ∀s,d (qImage q s)=r s)
    (he : ∀s,e (qImage q s)=r s) : d=e :=
  LessMore.factor_unique_on_image q r d e hd he

/-- No ambient codomain inhabitant is needed for an empty reached image. -/
theorem C3_T1_empty_reached (W V : Type) (q : Empty → W) (r : Empty → V) :
    Recovers q r := by
  apply (C3_T1_recovery_iff q r).mpr
  intro s
  exact Empty.elim s

def JointlySeparates {S I : Type} {V : I → Type} (r : (i:I) → S → V i) : Prop :=
  ∀s t,(∀i,r i s=r i t) → s=t

theorem C3_T1_complete_retention_injective {S W I : Type} {V : I → Type}
    (q : S → W) (r : (i:I) → S → V i)
    (sep : JointlySeparates r) (retained : ∀i,Recovers q (r i)) :
    Function.Injective q := by
  intro s t h
  apply sep s t
  intro i
  exact (C3_T1_recovery_iff q (r i)).mp (retained i) s t h

theorem C3_T1_injective_retains {S W V : Type} (q : S → W) (r : S → V)
    (h : Function.Injective q) : Recovers q r := by
  apply (C3_T1_recovery_iff q r).mpr
  intro s t he
  exact congrArg r (h he)

theorem C3_T1_cardinality_boundary {S W I : Type} [Fintype S] [Fintype W]
    {V : I → Type} (q : S → W) (r : (i:I) → S → V i)
    (sep : JointlySeparates r) (retained : ∀i,Recovers q (r i)) :
    Fintype.card S ≤ Fintype.card W :=
  Fintype.card_le_of_injective q (C3_T1_complete_retention_injective q r sep retained)

/-- Retention can be restricted, but that does not establish full parent coverage. -/
theorem C3_T1_scope_restriction {S W V : Type} (q:S→W) (r:S→V)
    (D:S→Prop) (h:Recovers q r) : Recovers (fun s:{x // D x}=>q s.val)
      (fun s:{x // D x}=>r s.val) := by
  apply (C3_T1_recovery_iff _ _).mpr
  intro s t he
  exact (C3_T1_recovery_iff q r).mp h s.val t.val he

theorem C3_T1_readouts_equal_on_whole_fibers {S W I : Type} {V:I→Type}
    (q:S→W) (r:(i:I)→S→V i) (h:∀i,Recovers q (r i)) :
    Recovers q (fun s i=>r i s) := by
  apply (C3_T1_recovery_iff _ _).mpr
  intro s t he
  funext i
  exact (C3_T1_recovery_iff _ _).mp (h i) s t he

end C3.Boundary
