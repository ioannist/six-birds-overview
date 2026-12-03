import ReceiptGeneration.Rank.StructuralExclusion
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

namespace ReceiptGeneration.Rank.ExactPairCount
open ReceiptGeneration.Rank.Instances
open ReceiptGeneration.Rank.VerifiedCounts
open ReceiptGeneration.Rank.StructuralCount
open ReceiptGeneration.Rank.StructuralExclusion

def covers (K : List (Fin 121)) (B : List (Fin 121)) : Bool :=
  B.all (provisionCheck problem2 K)

theorem covers_sound {K B : List (Fin 121)} (h : covers K B = true) :
    ∀ i, i ∈ B → provisionCheck problem2 K i = true :=
  List.all_eq_true.mp h

def obstructionCheck (B : List (Fin 121)) : Bool :=
  covers mapSet B || (covers threeSet B || (covers extra0 B ||
  (covers extra1 B || (covers extra2 B || covers extra3 B))))

theorem obstruction_sound (B : List (Fin 121))
    (h : obstructionCheck B = true) : ¬ problem2.Generates B := by
  simp only [obstructionCheck, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact invariant_excludes problem2 mapSet table_closed.1 B
      (covers_sound h) 1 map_set_excludes.1 map_set_excludes.2
  · exact invariant_excludes problem2 threeSet table_closed.2 B
      (covers_sound h) 12 three_set_excludes.1 three_set_excludes.2
  · exact invariant_excludes problem2 extra0 extra0_closed B
      (covers_sound h) 3 extra0_missing.1 extra0_missing.2
  · exact invariant_excludes problem2 extra1 extra1_closed B
      (covers_sound h) 1 extra1_missing.1 extra1_missing.2
  · exact invariant_excludes problem2 extra2 extra2_closed B
      (covers_sound h) 1 extra2_missing.1 extra2_missing.2
  · exact invariant_excludes problem2 extra3 extra3_closed B
      (covers_sound h) 3 extra3_missing.1 extra3_missing.2

def goodPair (B : List (Fin 121)) : Bool :=
  B.any (fun i => decide (i ∈ threeProviders)) &&
  B.any (fun i => decide (i ∈ swapProviders))

def goodPairs : List (List (Fin 121)) := (providerPairs 121).filter goodPair

theorem good_pairs_count : goodPairs.length = 160 := by decide

end ReceiptGeneration.Rank.ExactPairCount
