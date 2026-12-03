import EffectiveReceipts.Receipt.Erasure

namespace EffectiveReceipts.Receipt

def lift {G B W} (P : @SourcingPolicy G B W) :
    {r : Nat} → WitnessTree W r → ReceiptDerivation P r
  | _,.seed r w => .seed r w (P.seedEvent r w) rfl
  | _,.rule F r w order cover child =>
      .rule F r w order cover (fun p=>lift P (child p)) (P.ruleEvent F r w order) rfl

@[simp] theorem erase_lift {G B W} (P : @SourcingPolicy G B W)
    {r} (d : WitnessTree W r) : eraseWitness (lift P d)=d := by
  induction d with
  | seed r w => rfl
  | rule F r w o cover child ih =>
      simp only [lift,eraseWitness]
      congr 1
      funext p
      exact ih p

theorem lift_complete {G B W} (P : @SourcingPolicy G B W)
    {r} (d : WitnessTree W r) :
    ∃e : ReceiptDerivation P r, eraseWitness e=d := ⟨lift P d,erase_lift P d⟩

theorem lifted_derivability_iff {G B W} (P : @SourcingPolicy G B W)
    (C : WitnessComplete W) (r : Nat) :
    Nonempty (ReceiptDerivation P r) ↔ Derivable G B r := by
  constructor
  · rintro ⟨d⟩; exact erase_sound d
  · rintro ⟨d⟩
    obtain ⟨w⟩ := WitnessTree.exists_witnessed C d
    exact ⟨lift P w⟩
end EffectiveReceipts.Receipt
