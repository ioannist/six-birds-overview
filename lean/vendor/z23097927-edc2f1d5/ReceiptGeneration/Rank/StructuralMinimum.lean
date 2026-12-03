import ReceiptGeneration.Rank.PairCertificates
import ReceiptGeneration.Rank.ObstructionRows
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
namespace ReceiptGeneration.Rank.StructuralMinimum
open ReceiptGeneration.Rank.Instances ReceiptGeneration.Rank.VerifiedCounts
open ReceiptGeneration.Rank.ExactPairCount ReceiptGeneration.Rank.ObstructionRows
open ReceiptGeneration.Rank.PairCertificates

/-- The census lists each two-element provider subset once, in increasing order. -/
theorem providerPairs_iff (B : List (Fin 121)) :
    B ∈ providerPairs 121 ↔
      ∃ i j : Fin 121, i.val < j.val ∧ B = [i,j] := by
  simp [providerPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, eq_comm]

theorem certificates_checked :
    certificates.all (fun c => upperCheck problem2 c.1 c.2) = true := by
  simp [certificates, List.all_append, block0_sound, block1_sound, block2_sound, block3_sound, block4_sound, block5_sound, block6_sound, block7_sound, block8_sound, block9_sound, block10_sound, block11_sound, block12_sound, block13_sound, block14_sound, block15_sound, block16_sound, block17_sound, block18_sound, block19_sound, block20_sound, block21_sound, block22_sound, block23_sound, block24_sound, block25_sound, block26_sound, block27_sound, block28_sound, block29_sound, block30_sound, block31_sound]

theorem certificate_pairs : certificates.map Prod.fst = goodPairs := by decide

theorem pair_check_iff (B : List (Fin 121)) (hB : B ∈ providerPairs 121) :
    generatesCheck problem2 B = true ↔ goodPair B = true := by
  rw [generatesCheck_iff]
  constructor
  · intro hg
    by_contra hn
    have hf : goodPair B = false := by cases h : goodPair B <;> simp_all
    exact (obstruction_sound B (other_pairs_obstructed B hB hf)) hg
  · intro hg
    have hm : B ∈ goodPairs := List.mem_filter.mpr ⟨hB,hg⟩
    rw [← certificate_pairs] at hm
    obtain ⟨c,hc,heq⟩ := List.mem_map.mp hm
    have hcheck := (List.all_eq_true.mp certificates_checked) c hc
    have hgen := upperCheck_sound problem2 c.1 c.2 hcheck
    exact heq ▸ hgen

theorem minimum_two_count :
    ((providerPairs 121).filter (generatesCheck problem2)).length = 160 := by
  have heq : (providerPairs 121).filter (generatesCheck problem2) = goodPairs := by
    apply List.filter_congr
    intro B hB
    exact Bool.eq_iff_iff.mpr (pair_check_iff B hB)
  rw [heq]
  exact good_pairs_count

noncomputable def semanticGeneratingPairs : List (List (Fin 121)) := by
  classical
  exact (providerPairs 121).filter (fun B => decide (problem2.Generates B))

theorem minimum_two_semantic_count : semanticGeneratingPairs.length = 160 := by
  classical
  unfold semanticGeneratingPairs
  have heq : (providerPairs 121).filter (fun B => decide (problem2.Generates B)) =
      (providerPairs 121).filter (generatesCheck problem2) := by
    apply List.filter_congr
    intro B _
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (generatesCheck_iff problem2 B).symm
  rw [heq]
  exact minimum_two_count

/-- Every admitted provider subset of size at most one fails to generate. -/
theorem no_short_basis (B : List (Fin 121)) (hB : B.length ≤ 1) :
    ¬ problem2.Generates B := by
  intro hg
  have hl := rank2.lower B hg
  omega

def shortSubsets : List (List (Fin 121)) :=
  [[]] ++ (List.finRange 121).map (fun i => [i])

theorem short_subsets_count :
    (shortSubsets.filter (generatesCheck problem2)).length = 0 := by
  have hnil : shortSubsets.filter (generatesCheck problem2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro B hB hc
    have hs : B.length ≤ 1 := by
      simp only [shortSubsets, List.mem_append, List.mem_singleton,
        List.mem_map] at hB
      rcases hB with h | ⟨i, _, h⟩
      · subst B; simp
      · subst B; simp
    exact (no_short_basis B hs) ((generatesCheck_iff problem2 B).mp hc)
  simp [hnil]

end ReceiptGeneration.Rank.StructuralMinimum
