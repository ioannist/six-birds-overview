import LessMore.Descent
import SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair

/-!
# LessMore.Repair

LDML-T4 packages the two exact repairs of one split-pair obstruction.

* Source repair keeps the target distinctions and refines the source lens.
* Target repair keeps the source lens and coarsens the target by the generated
  equivalence relation.

The universal properties use the project's reachable-image factorization, so
no surjectivity hypothesis on the declared source codomain is required.
-/

namespace LessMore

open SixBirdsIII

/-- Canonical source repair: retain old access and store the target readout. -/
def sourceRepair {X Q Y R : Type} (q : X → Q) (F : X → Y) (r : Y → R) :
    X → Q × R :=
  fun x => (q x, r (F x))

/-- Source repair retains the original lens. -/
theorem source_repair_retains {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    Coarsens (sourceRepair q F r) q := by
  apply kernelRefines_implies_coarsens
  intro x x' hrepair
  exact congrArg Prod.fst hrepair

/-- The target law descends after source repair. -/
theorem source_repair_lawful {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LawDescends (sourceRepair q F r) F r := by
  apply (lawDescends_iff_noSplitPair (sourceRepair q F r) F r).2
  intro x x' hrepair
  exact congrArg Prod.snd hrepair

/-- An actual obstruction makes the canonical source repair strict. -/
theorem source_repair_strict_of_split {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r →
      ∃ x x' : X,
        q x = q x' ∧ sourceRepair q F r x ≠ sourceRepair q F r x' := by
  rintro ⟨x, x', hq, htarget⟩
  refine ⟨x, x', hq, ?_⟩
  intro hrepair
  exact htarget (congrArg Prod.snd hrepair)

/-- Strict source repair is equivalent to existence of a split pair. -/
theorem source_repair_split_iff_hasSplitPair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    (∃ x x' : X,
      q x = q x' ∧ sourceRepair q F r x ≠ sourceRepair q F r x') ↔
      HasSplitPair q F r := by
  constructor
  · rintro ⟨x, x', hq, hrepair⟩
    refine ⟨x, x', hq, ?_⟩
    intro htarget
    exact hrepair (Prod.ext hq htarget)
  · exact source_repair_strict_of_split q F r

/-- Source universal property: every package retaining `q` and carrying the
target readout is finer than the pair lens.  Thus `sourceRepair` adds no
distinction not forced by those two requirements. -/
theorem source_repair_minimal {X Q Y R S : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (package : X → S)
    (hretains : FactorsThrough package q)
    (hcarries : LawDescends package F r) :
    Coarsens package (sourceRepair q F r) := by
  apply kernelRefines_implies_coarsens
  intro x x' hpackage
  have hqConstant : FiberConstant package q :=
    factorsThrough_implies_fiberConstant package q hretains
  have htargetConstant : FiberConstant package (TargetReadout F r) :=
    factorsThrough_implies_fiberConstant package (TargetReadout F r) hcarries
  exact Prod.ext
    (hqConstant x x' hpackage)
    (htargetConstant x x' hpackage)

/-- Re-export of the generated target repair relation from Foundations IV F2. -/
abbrev GeneratedTargetRepairRel {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) : R → R → Prop :=
  SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair.TargetRepairRel q F r

/-- Canonical target repair quotient. -/
abbrev TargetRepairQuotient {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) : Type :=
  SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair.TargetRepairQuotient q F r

/-- Quotient map on the target readout carrier. -/
def targetRepairClass {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    R → TargetRepairQuotient q F r :=
  SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair.targetRepairQuotient q F r

/-- Repaired target readout on `Y`. -/
def targetRepairMap {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    Y → TargetRepairQuotient q F r :=
  fun y => targetRepairClass q F r (r y)

/-- The repaired target is a coarsening of the original target readout. -/
theorem target_repair_coarsens {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    Coarsens r (targetRepairMap q F r) := by
  apply kernelRefines_implies_coarsens
  intro y y' htarget
  exact congrArg (targetRepairClass q F r) htarget

/-- The generated target coarsening makes the law descend. -/
theorem target_repair_lawful {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LawDescends q F (targetRepairMap q F r) := by
  apply (lawDescends_iff_noSplitPair q F (targetRepairMap q F r)).2
  intro x x' hq
  exact Quot.sound
    (SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair.TargetRepairRel.gen
      x x' hq)

/-- Any target map that repairs descent respects every generated target
identification. -/
theorem target_repair_respects {X Q Y R C : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (c : R → C)
    (hdesc : LawDescends q F (fun y => c (r y))) :
    ∀ {a b : R}, GeneratedTargetRepairRel q F r a b → c a = c b := by
  rcases hdesc with ⟨lower, hlower⟩
  intro a b hrel
  induction hrel with
  | refl a => rfl
  | symm hrel ih => exact ih.symm
  | trans hleft hright ihleft ihright => exact ihleft.trans ihright
  | gen x x' hsource =>
      have hImage : qImage q x = qImage q x' := by
        apply Subtype.ext
        exact hsource
      calc
        c (r (F x)) = lower (qImage q x) := (hlower x).symm
        _ = lower (qImage q x') := by rw [hImage]
        _ = c (r (F x')) := hlower x'

/-- If the original law already descends, the generated target relation carries
no nontrivial identification. -/
theorem target_repair_rel_eq_of_noSplitPair {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R)
    (hno : NoSplitPair q F r) :
    ∀ {a b : R}, GeneratedTargetRepairRel q F r a b → a = b := by
  intro a b hrel
  induction hrel with
  | refl a => rfl
  | symm hrel ih => exact ih.symm
  | trans hleft hright ihleft ihright => exact ihleft.trans ihright
  | gen x x' hq => exact hno x x' hq

/-- Target universal property: every target coarsening that makes descent
lawful factors through the generated quotient. -/
theorem target_repair_universal {X Q Y R C : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (c : R → C)
    (hdesc : LawDescends q F (fun y => c (r y))) :
    ∃ cbar : TargetRepairQuotient q F r → C,
      ∀ a : R, cbar (targetRepairClass q F r a) = c a := by
  let cbar : TargetRepairQuotient q F r → C :=
    Quot.lift c (fun a b hrel =>
      target_repair_respects q F r c hdesc hrel)
  refine ⟨cbar, ?_⟩
  intro a
  rfl

/-- The target factor supplied by the universal property is unique. -/
theorem target_repair_factor_unique {X Q Y R C : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (c : R → C)
    (cbar cbar' : TargetRepairQuotient q F r → C)
    (hcbar : ∀ a : R, cbar (targetRepairClass q F r a) = c a)
    (hcbar' : ∀ a : R, cbar' (targetRepairClass q F r a) = c a) :
    cbar = cbar' := by
  funext z
  refine Quot.inductionOn z ?_
  intro a
  exact (hcbar a).trans (hcbar' a).symm

/-- Factorization form of target minimality. -/
theorem target_repair_minimal {X Q Y R C : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (c : R → C)
    (hdesc : LawDescends q F (fun y => c (r y))) :
    FactorsThrough (targetRepairMap q F r) (fun y => c (r y)) := by
  rcases target_repair_universal q F r c hdesc with ⟨cbar, hcbar⟩
  refine ⟨fun y => cbar y.val, ?_⟩
  intro y
  change cbar (targetRepairClass q F r (r y)) = c (r y)
  exact hcbar (r y)

/-- Order form of target minimality: the canonical repair is the finest target
coarsening that makes the law descend. -/
theorem target_repair_minimal_order {X Q Y R C : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (c : R → C)
    (hdesc : LawDescends q F (fun y => c (r y))) :
    Coarsens (targetRepairMap q F r) (fun y => c (r y)) := by
  apply kernelRefines_implies_coarsens
  exact factorsThrough_implies_fiberConstant
    (targetRepairMap q F r) (fun y => c (r y))
    (target_repair_minimal q F r c hdesc)

/-- An actual obstruction forces the target repair to merge two values that the
old target readout kept distinct. -/
theorem target_repair_strict_of_split {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    HasSplitPair q F r →
      ∃ y y' : Y,
        r y ≠ r y' ∧ targetRepairMap q F r y = targetRepairMap q F r y' := by
  rintro ⟨x, x', hq, htarget⟩
  refine ⟨F x, F x', htarget, ?_⟩
  exact Quot.sound
    (SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair.TargetRepairRel.gen
      x x' hq)

/-- LDML-T4 in one record-free conjunction: both repairs are lawful and each
is ordered correctly relative to the unrepaired interface.  The separate
minimality theorems above supply the universal clauses. -/
theorem dual_repair_normal_form {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    Coarsens (sourceRepair q F r) q ∧
      LawDescends (sourceRepair q F r) F r ∧
      Coarsens r (targetRepairMap q F r) ∧
      LawDescends q F (targetRepairMap q F r) := by
  exact ⟨source_repair_retains q F r,
    source_repair_lawful q F r,
    target_repair_coarsens q F r,
    target_repair_lawful q F r⟩

end LessMore
