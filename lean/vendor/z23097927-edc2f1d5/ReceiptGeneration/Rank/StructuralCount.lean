import ReceiptGeneration.Rank.VerifiedCounts
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

namespace ReceiptGeneration.Rank.StructuralCount
open ReceiptGeneration.Rank.Instances ReceiptGeneration.Rank.VerifiedCounts

def noMapBits : List Bool := [true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
def noMap (x : Fin 121) : Bool := (noMapBits[x.val]?).getD false
def noThreeBits : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false,true,true]
def noThree (x : Fin 121) : Bool := (noThreeBits[x.val]?).getD false

def mapSet : List (Fin 121) := (List.finRange 121).filter noMap
def threeSet : List (Fin 121) := (List.finRange 121).filter noThree

theorem table_lengths : noMapBits.length = 121 ∧ noThreeBits.length = 121 := by decide
theorem table_sets : mapSet = invariantSet0 ∧ threeSet = invariantSet1 := by decide
theorem table_sizes : mapSet.length = 88 ∧ threeSet.length = 101 := by decide
theorem table_closed : invariantCheck problem2 mapSet = true ∧ invariantCheck problem2 threeSet = true := by decide

def mapEscapers : List (Fin 121) :=
  [1,3,4,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,73,74,75,76,77,79,80,81,82,83,84,85,86,87,88]
def swapProviders : List (Fin 121) := [27,33,36,39,75,81,84,87]
def threeProviders : List (Fin 121) :=
  [12,16,18,19,55,56,63,64,67,68,69,70,103,104,111,112,115,116,117,118]

theorem provider_groups :
    (∀ i : Fin 121, provisionCheck problem2 mapSet i = false ↔ i ∈ mapEscapers) ∧
    (∀ i : Fin 121, provisionCheck problem2 threeSet i = false ↔ i ∈ threeProviders) := by
  decide

theorem provider_group_sizes :
    mapEscapers.length = 33 ∧ swapProviders.length = 8 ∧
    threeProviders.length = 20 := by decide

/-- The eight providers carry record 3 (the swap) together with record 1 or 4
(a constant). The twenty carry one of the four three-cell relations. -/
theorem provider_provisions :
    (∀ i : Fin 121,
      (3 ∈ problem2.provides i ∧ (1 ∈ problem2.provides i ∨
        4 ∈ problem2.provides i)) ↔ i ∈ swapProviders) ∧
    (∀ i : Fin 121,
      (12 ∈ problem2.provides i ∨ 16 ∈ problem2.provides i ∨
        18 ∈ problem2.provides i ∨ 19 ∈ problem2.provides i) ↔
        i ∈ threeProviders) := by
  decide

theorem map_set_excludes : (1 : Fin 121) ∈ problem2.target ∧ (1 : Fin 121) ∉ mapSet := by
  decide
theorem three_set_excludes : (12 : Fin 121) ∈ problem2.target ∧
    (12 : Fin 121) ∉ threeSet := by decide

theorem must_escape {n a : Nat} (P : Problem n a) (K : List (Fin n))
    (hc : invariantCheck P K = true) (x : Fin n)
    (hx : x ∈ P.target) (hn : x ∉ K) (B : List (Fin a))
    (hg : P.Generates B) : ∃ i ∈ B, provisionCheck P K i = false := by
  by_contra h
  have all_inside : ∀ i, i ∈ B → provisionCheck P K i = true := by
    intro i hi
    cases hi' : provisionCheck P K i with
    | true => rfl
    | false => exact False.elim (h ⟨i, hi, hi'⟩)
  exact invariant_excludes P K hc B all_inside x hx hn hg

theorem generating_needs_both (B : List (Fin 121)) (hg : problem2.Generates B) :
    (∃ i ∈ B, i ∈ mapEscapers) ∧ (∃ j ∈ B, j ∈ threeProviders) := by
  obtain ⟨hm,ht⟩ := table_closed
  obtain ⟨xm,xmn⟩ := map_set_excludes
  obtain ⟨xt,xtn⟩ := three_set_excludes
  have em := must_escape problem2 mapSet hm 1 xm xmn B hg
  have et := must_escape problem2 threeSet ht 12 xt xtn B hg
  exact ⟨em.imp (fun i hi => ⟨hi.1,(provider_groups.1 i).mp hi.2⟩),
    et.imp (fun i hi => ⟨hi.1,(provider_groups.2 i).mp hi.2⟩)⟩

end ReceiptGeneration.Rank.StructuralCount
