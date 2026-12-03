import EffectiveReceipts.Receipt.Derivation

namespace EffectiveReceipts.Receipt

def eraseWitness {G B W} {P : @SourcingPolicy G B W} :
    {r : Nat} → ReceiptDerivation P r → WitnessTree W r
  | _,.seed r w _ _ => .seed r w
  | _,.rule F r w order cover child _ _ =>
      .rule F r w order cover (fun p=>eraseWitness (child p))

def erase {G B W} {P : @SourcingPolicy G B W} {r}
    (d : ReceiptDerivation P r) : ProofTree G B r :=
  (eraseWitness d).ordinary

theorem erase_sound {G B W} {P : @SourcingPolicy G B W} {r}
    (d : ReceiptDerivation P r) : Derivable G B r := ⟨erase d⟩
end EffectiveReceipts.Receipt
