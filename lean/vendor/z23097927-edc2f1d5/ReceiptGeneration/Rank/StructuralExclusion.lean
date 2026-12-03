import ReceiptGeneration.Rank.StructuralCount
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
namespace ReceiptGeneration.Rank.StructuralExclusion
open ReceiptGeneration.Rank.Instances ReceiptGeneration.Rank.StructuralCount ReceiptGeneration.Rank.VerifiedCounts

def extra0 : List (Fin 121) := [0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,29,30,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,77,78,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120]
theorem extra0_closed : invariantCheck problem2 extra0 = true := by decide
theorem extra0_missing : (3 : Fin 121) ∈ problem2.target ∧ (3 : Fin 121) ∉ extra0 := by decide

def extra1 : List (Fin 121) := [0,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,30,31,34,35,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,78,79,82,83,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120]
theorem extra1_closed : invariantCheck problem2 extra1 = true := by decide
theorem extra1_missing : (1 : Fin 121) ∈ problem2.target ∧ (1 : Fin 121) ∉ extra1 := by decide

def extra2 : List (Fin 121) := [0,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,30,32,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,78,80,86,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120]
theorem extra2_closed : invariantCheck problem2 extra2 = true := by decide
theorem extra2_missing : (1 : Fin 121) ∈ problem2.target ∧ (1 : Fin 121) ∉ extra2 := by decide

def extra3 : List (Fin 121) := [0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,29,30,32,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,76,77,78,80,85,86,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120]
theorem extra3_closed : invariantCheck problem2 extra3 = true := by decide
theorem extra3_missing : (3 : Fin 121) ∈ problem2.target ∧ (3 : Fin 121) ∉ extra3 := by decide

end ReceiptGeneration.Rank.StructuralExclusion
