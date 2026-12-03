import ReceiptGeneration.Rank.Instances
import ReceiptGeneration.Adapters.P12

namespace ReceiptGeneration.Rank.VerifiedCounts
open ReceiptGeneration.Finite ReceiptGeneration.Rank.Instances

def providerModel {n a : Nat} (P : Problem n a) (B : List (Fin a)) : Model n :=
  ⟨fun x => decide (x ∈ P.initial B), P.rules⟩

def generatesCheck {n a : Nat} (P : Problem n a) (B : List (Fin a)) : Bool :=
  P.target.all (solve (providerModel P B))

theorem generatesCheck_iff {n a : Nat} (P : Problem n a) (B : List (Fin a)) :
    generatesCheck P B = true ↔ P.Generates B := by
  simp only [generatesCheck, List.all_eq_true]
  constructor
  · intro h x hx
    have h' := (ReceiptGenerationP12.RG_T1_finite (providerModel P B) x).mp (h x hx)
    simpa [providerModel, Problem.grammar] using h'
  · intro h x hx
    apply (ReceiptGenerationP12.RG_T1_finite (providerModel P B) x).mpr
    simpa [providerModel, Problem.grammar] using h x hx

theorem minimum_zero_count :
    (([[]] : List (List (Fin 10))).filter (generatesCheck problem0)).length = 1 := by
  decide

theorem minimum_one_count :
    ((List.finRange 16).filter (fun i => generatesCheck problem1 [i])).length = 5 := by
  decide

def providerPairs (a : Nat) : List (List (Fin a)) :=
  (List.finRange a).flatMap (fun i =>
    ((List.finRange a).filter (fun j => i.val < j.val)).map (fun j => [i,j]))

-- The pair predicate reflects semantic generation by `generatesCheck_iff`.
-- The full census is tested separately because kernel reduction is expensive.

end ReceiptGeneration.Rank.VerifiedCounts
