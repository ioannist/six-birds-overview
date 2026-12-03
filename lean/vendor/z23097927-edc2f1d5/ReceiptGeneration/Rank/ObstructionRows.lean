import ReceiptGeneration.Rank.ExactPairCount
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
namespace ReceiptGeneration.Rank.ObstructionRows
open ReceiptGeneration.Rank.ExactPairCount ReceiptGeneration.Rank.VerifiedCounts

def pairRow (i : Fin 121) : List (List (Fin 121)) :=
  ((List.finRange 121).filter (fun j => i.val < j.val)).map (fun j => [i,j])

theorem every_row : ∀ i : Fin 121, ∀ B ∈ pairRow i,
    goodPair B = false → obstructionCheck B = true := by
  intro i
  fin_cases i <;> decide

theorem other_pairs_obstructed :
    ∀ B ∈ providerPairs 121, goodPair B = false → obstructionCheck B = true := by
  intro B hB
  change B ∈ (List.finRange 121).flatMap pairRow at hB
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hB
  exact every_row i B hi

end ReceiptGeneration.Rank.ObstructionRows
