import ReceiptGeneration.Finite
import EffectiveReceipts.Closure
import EffectiveReceipts.FiniteCarrier
import EffectiveReceipts.FiniteSupport
import EffectiveReceipts.Adapters.BeforeBirds
import EffectiveReceipts.Receipt.History

/-! Canonical Phase-1 bridge. Ordered source-bearing rule tokens are translated
into Project 12's finite-set semantic rule relation. Duplicates disappear only
in the logical premise set; original tokens and histories remain in the source. -/
namespace ReceiptGenerationP12
open ReceiptGeneration
universe u
variable {U : Type u} [DecidableEq U]

def horn (G : RuleGrammar U) : EffectiveReceipts.RuleSystem U :=
  fun F x => ∃ r, G.allowed r ∧ (G.inputs r).toFinset = F ∧ G.output r = x

theorem stage_bridge (G : RuleGrammar U) (B : U → Prop) (n : Nat) (x : U) :
    x ∈ EffectiveReceipts.stage (horn G) B n ↔ Stage G B n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (x ∈ EffectiveReceipts.stage (horn G) B n ∨
      ∃ F, horn G F x ∧ ∀ z ∈ F, z ∈ EffectiveReceipts.stage (horn G) B n) ↔
      (Stage G B n x ∨ ∃ r, G.allowed r ∧ G.output r = x ∧
       ∀ i : Fin (G.inputs r).length, Stage G B n ((G.inputs r).get i))
    constructor
    · rintro (old | ⟨F,⟨r,hr,hF,hx⟩,hp⟩)
      · exact Or.inl ((ih x).mp old)
      · refine Or.inr ⟨r,hr,hx,fun i => (ih _).mp (hp _ ?_)⟩
        rw [← hF]
        exact List.mem_toFinset.mpr (List.get_mem _ _)
    · rintro (old | ⟨r,hr,hx,hp⟩)
      · exact Or.inl ((ih x).mpr old)
      · refine Or.inr ⟨(G.inputs r).toFinset,⟨r,hr,rfl,hx⟩,?_⟩
        intro z hz
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hz)
        exact (ih z).mpr (hi ▸ hp i)

theorem closure_bridge (G : RuleGrammar U) (B : U → Prop) (x : U) :
    x ∈ EffectiveReceipts.closure (horn G) B ↔ Closure G B x := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,(stage_bridge G B n x).mp hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,(stage_bridge G B n x).mpr hn⟩

/-- An actual finite Project 12 proof, constructed from the supplied derivation.
When a semantic premise repeats, choose a witnessed occurrence; this is a
logical projection, not a history-preserving renaming. -/
noncomputable def toP12 {G : RuleGrammar U} {B : U → Prop} {x : U}
    (d : Derivation G B x) : EffectiveReceipts.ProofTree (horn G) B x := by
  classical
  induction d with
  | seed x hb => exact .seed x hb
  | rule r hr ds ih =>
      refine .rule (G.inputs r).toFinset (G.output r) ⟨r,hr,rfl,rfl⟩ ?_
      intro p
      have hm : p.val ∈ G.inputs r := List.mem_toFinset.mp p.property
      have hex : ∃ i, (G.inputs r).get i = p.val := List.mem_iff_get.mp hm
      let i := Classical.choose hex
      have hi : (G.inputs r).get i = p.val := Classical.choose_spec hex
      exact hi ▸ ih i

theorem free_iff_generated (G : RuleGrammar U) (B : U → Prop)
    (id : Nat) (name : String) (x : U) :
    BeforeBirds.Free (EffectiveReceipts.beforeBirdsPackage (horn G) B id name) x ↔
    Closure G B x := closure_bridge G B x

/-- This bridge constructs finite termination from Project 12's cardinal-growth
proof; it does not assert that a particular worklist already produced closure. -/
theorem finite_stabilization [Fintype U] (G : RuleGrammar U) (B : U → Prop) :
    ∃ k ≤ Fintype.card U - (EffectiveReceipts.finiteStage (horn G) B 0).card,
      ∀ x, Stage G B (k+1) x ↔ Stage G B k x := by
  obtain ⟨k,hk,he⟩ := EffectiveReceipts.finite_stage_stabilizes (horn G) B
  refine ⟨k,hk,fun x => ?_⟩
  rw [← stage_bridge G B (k+1) x, ← stage_bridge G B k x, he]

/-- The actual bounded Boolean stage program is complete at `n` rounds. -/
theorem RG_T1_finite {n : Nat} (M : ReceiptGeneration.Finite.Model n) (x : Fin n) :
    ReceiptGeneration.Finite.solve M x = true ↔
      Closure M.grammar (fun z => M.seeds z = true) x := by
  classical
  let G := horn M.grammar
  let B : Set (Fin n) := {z | M.seeds z = true}
  constructor
  · exact ReceiptGeneration.Finite.solver_sound M x
  · intro hx
    have er : x ∈ EffectiveReceipts.closure G B :=
      (closure_bridge M.grammar B x).mpr hx
    obtain ⟨k,hk,he⟩ := EffectiveReceipts.finite_stage_stabilizes G B
    have hkn : k ≤ n := by
      have h := Nat.le_trans hk (Nat.sub_le (Fintype.card (Fin n)) _)
      simpa only [Fintype.card_fin] using h
    have closed : EffectiveReceipts.RuleClosed G (EffectiveReceipts.stage G B k) :=
      (EffectiveReceipts.ruleClosed_iff_advance_eq G _).mpr he
    have seed_in : B ⊆ EffectiveReceipts.stage G B k :=
      EffectiveReceipts.stage_mono G B (Nat.zero_le k)
    have at_k : x ∈ EffectiveReceipts.stage G B k :=
      EffectiveReceipts.closure_least G B seed_in closed er
    have at_n := EffectiveReceipts.stage_mono G B hkn at_k
    exact (ReceiptGeneration.Finite.stages_reflect M n x).mpr
      ((stage_bridge M.grammar B n x).mp at_n)

/-- The synchronous Boolean iterator reaches closure after at most one strict
round per initially absent record. Every later iteration has the same value. -/
theorem finite_iteration_exact {n : Nat} (M : ReceiptGeneration.Finite.Model n) :
    ∃ k ≤ n - (Finset.univ.filter (fun x : Fin n => M.seeds x = true)).card,
      ∀ j ≥ k, ∀ x : Fin n,
        ReceiptGeneration.Finite.stages M j x = true ↔
          Closure M.grammar (fun z => M.seeds z = true) x := by
  classical
  let G := horn M.grammar
  let B : Set (Fin n) := {z | M.seeds z = true}
  obtain ⟨k, hk, he⟩ := EffectiveReceipts.finite_stage_stabilizes G B
  have hcard : (EffectiveReceipts.finiteStage G B 0).card =
      (Finset.univ.filter (fun x : Fin n => M.seeds x = true)).card := by
    congr 1
    ext x
    simp [B, EffectiveReceipts.mem_finiteStage, EffectiveReceipts.stage]
  refine ⟨k, ?_, ?_⟩
  · simpa only [Fintype.card_fin, hcard] using hk
  · intro j hkj x
    constructor
    · intro h
      exact ⟨j, (ReceiptGeneration.Finite.stages_reflect M j x).mp h⟩
    · intro hx
      have er : x ∈ EffectiveReceipts.closure G B :=
        (closure_bridge M.grammar B x).mpr hx
      have closed : EffectiveReceipts.RuleClosed G (EffectiveReceipts.stage G B k) :=
        (EffectiveReceipts.ruleClosed_iff_advance_eq G _).mpr he
      have seed_in : B ⊆ EffectiveReceipts.stage G B k :=
        EffectiveReceipts.stage_mono G B (Nat.zero_le k)
      have at_k : x ∈ EffectiveReceipts.stage G B k :=
        EffectiveReceipts.closure_least G B seed_in closed er
      have at_j := EffectiveReceipts.stage_mono G B hkj at_k
      exact (ReceiptGeneration.Finite.stages_reflect M j x).mpr
        ((stage_bridge M.grammar B j x).mp at_j)

end ReceiptGenerationP12
