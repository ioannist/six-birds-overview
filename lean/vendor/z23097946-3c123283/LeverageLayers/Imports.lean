import LessMore.Repair
import PublicObjectivity.General.PaperAdditions
import EffectiveReceipts.Verifier.Core
import Mathlib


namespace LeverageLayers
/-- L1-T7: the nonempty codomain is the precise extension hypothesis. -/
theorem factorsThrough_iff_total {Z O V : Type} [Nonempty V]
    (q : Z → O) (s : Z → V) :
    LessMore.FactorsThrough q s ↔ ∃ f : O → V, ∀ z, s z = f (q z) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun o => if h : o ∈ Set.range q then f ⟨o, h⟩ else Classical.choice inferInstance, ?_⟩
    intro z
    simpa [SixBirdsIII.qImage] using (hf z).symm
  · rintro ⟨f, hf⟩
    exact ⟨fun o => f o.val, fun z => (hf z).symm⟩
end LeverageLayers

namespace LeverageLayers.ImportChecks
/-- L1-I1, with the exact imported image-relative statement. -/
theorem fiber {X O V : Type} (q : X → O) (s : X → V) :
    LessMore.FiberConstant q s ↔ LessMore.FactorsThrough q s :=
  LessMore.fiberConstant_iff_factorsThrough q s

theorem descent {X Q Y R : Type} (q : X → Q) (F : X → Y) (r : Y → R) :
    LessMore.LawDescends q F r ↔ LessMore.NoSplitPair q F r :=
  LessMore.lawDescends_iff_noSplitPair q F r

theorem sourceRepair {X Q Y R S : Type} (q : X → Q) (F : X → Y) (r : Y → R)
    (package : X → S) (retains : LessMore.FactorsThrough package q)
    (carries : LessMore.LawDescends package F r) :
    LessMore.Coarsens package (LessMore.sourceRepair q F r) :=
  LessMore.source_repair_minimal q F r package retains carries

theorem targetRepair {X Q Y R C : Type} (q : X → Q) (F : X → Y) (r : Y → R)
    (c : R → C) (h : LessMore.LawDescends q F (fun y => c (r y))) :
    LessMore.FactorsThrough (LessMore.targetRepairMap q F r) (fun y => c (r y)) :=
  LessMore.target_repair_minimal q F r c h

open PublicObjectivity

theorem coarsening {W I Test : Type} {U : I → Type} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F G : PublicTestSet D) :
    (∃ ψ : Set.range (pooled F) → Set.range (pooled G), Function.Surjective ψ ∧
      ∀ a : W, ψ ⟨pooled F a, ⟨a,rfl⟩⟩ = ⟨pooled G a, ⟨a,rfl⟩⟩) ↔
    (∀ a b : W, publicKernel F a b → publicKernel G a b) :=
  PublicObjectivity.General.readout_surjection_iff_kernel F G

theorem coarsening_unique {W I Test : Type} {U : I → Type} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F G : PublicTestSet D)
    (h : ∀ a b : W, publicKernel F a b → publicKernel G a b) :
    _root_.ExistsUnique (fun ψ : Set.range (pooled F) → Set.range (pooled G) => Function.Surjective ψ ∧
      ∀ a : W, ψ ⟨pooled F a, ⟨a,rfl⟩⟩ = ⟨pooled G a, ⟨a,rfl⟩⟩) :=
  PublicObjectivity.General.readout_surjection_existsUnique F G h

theorem no_final_auditor {A : EffectiveReceipts.Oracle}
    (V : EffectiveReceipts.Verifier.EffectiveVerifier A) :
    ¬(EffectiveReceipts.Verifier.SoundBoth V ∧ EffectiveReceipts.Verifier.CompleteBoth V) :=
  EffectiveReceipts.Verifier.no_final_halting_auditor V
end LeverageLayers.ImportChecks
