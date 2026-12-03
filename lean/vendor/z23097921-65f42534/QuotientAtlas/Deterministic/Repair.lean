import QuotientAtlas.Deterministic.Descent
import LessMore.Repair

/-!
# QuotientAtlas.Deterministic.Repair

The two exact F2 repairs are retained as different ordered constructions:
source refinement adds the missing target readout, while target repair coarsens
the target by the least generated equivalence.
-/

namespace QuotientAtlas.Deterministic

abbrev SourceRepair := @LessMore.sourceRepair
abbrev GeneratedTargetRepairRel := @LessMore.GeneratedTargetRepairRel
abbrev TargetRepairQuotient := @LessMore.TargetRepairQuotient
abbrev TargetRepairMap := @LessMore.targetRepairMap
/-- Source refinement is lawful and minimal among packages retaining the source
lens and carrying the target readout. -/
theorem source_repair_minimal {X Q Y R S : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (package : X → S)
    (hretains : LessMore.FactorsThrough package q)
    (hcarries : LessMore.LawDescends package F r) :
    LessMore.Coarsens package (LessMore.sourceRepair q F r) :=
  LessMore.source_repair_minimal q F r package hretains hcarries

/-- The generated target quotient is lawful and finest among target
coarsenings that repair descent. -/
theorem target_repair_minimal_order {X Q Y R C : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) (c : R → C)
    (hdesc : LessMore.LawDescends q F (fun y => c (r y))) :
    LessMore.Coarsens (LessMore.targetRepairMap q F r) (fun y => c (r y)) :=
  LessMore.target_repair_minimal_order q F r c hdesc

/-- Both repairs are lawful and point in opposite quotient orders. -/
theorem dual_repair_normal_form {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LessMore.Coarsens (LessMore.sourceRepair q F r) q ∧
      LessMore.LawDescends (LessMore.sourceRepair q F r) F r ∧
      LessMore.Coarsens r (LessMore.targetRepairMap q F r) ∧
      LessMore.LawDescends q F (LessMore.targetRepairMap q F r) :=
  LessMore.dual_repair_normal_form q F r

/-- Public QAT-T3 dual-repair face. -/
theorem QAT_T3_dual_repair_normal_form {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LessMore.Coarsens (SourceRepair q F r) q ∧
      LessMore.LawDescends (SourceRepair q F r) F r ∧
      LessMore.Coarsens r (TargetRepairMap q F r) ∧
      LessMore.LawDescends q F (TargetRepairMap q F r) := by
  exact LessMore.dual_repair_normal_form q F r

end QuotientAtlas.Deterministic
