import EffectiveReceipts.Receipt.Policy

namespace EffectiveReceipts.Receipt

/-- The order is a finite LIST covering a semantic finite SET. It may repeat a
premise, and the chosen shared child is replayed at each use in tree semantics. -/
inductive WitnessTree {G B} (W : WitnessSystem G B) : Nat → Type where
  | seed (r) (w : W.Seed r) : WitnessTree W r
  | rule (F : Finset Nat) (r) (w : W.Rule F r)
      (order : List {x // x∈F}) (covers : ∀p, p∈order)
      (children : (p : {x // x∈F}) → WitnessTree W p.val) : WitnessTree W r

inductive ReceiptDerivation {G B W} (P : @SourcingPolicy G B W) : Nat → Type where
  | seed (r) (w : W.Seed r) (event : NodeEvent)
      (binding : event=P.seedEvent r w) : ReceiptDerivation P r
  | rule (F : Finset Nat) (r) (w : W.Rule F r)
      (order : List {x // x∈F}) (covers : ∀p, p∈order)
      (children : (p : {x // x∈F}) → ReceiptDerivation P p.val)
      (event : NodeEvent) (binding : event=P.ruleEvent F r w order) : ReceiptDerivation P r

namespace WitnessTree

def ordinary {G B W} : {r : Nat} → @WitnessTree G B W r → ProofTree G B r
  | _,.seed r w => .seed r (W.seedSound w)
  | _,.rule F r w _ _ child => .rule F r (W.ruleSound w) (fun p=>ordinary (child p))

/-- This is only an EXISTENCE bridge from Prop memberships. It uses classical
witness selection. The uniform receipt compiler does not execute this function. -/
theorem exists_witnessed {G B W} (C : @WitnessComplete G B W)
    {r} (d : ProofTree G B r) : Nonempty (WitnessTree W r) := by
  classical
  induction d with
  | seed r h => exact ⟨.seed r (Classical.choice (C.seeds r h))⟩
  | rule F r h children ih =>
      exact ⟨.rule F r (Classical.choice (C.rules F r h)) F.attach.toList
        (by intro p; simp) (fun p=>Classical.choice (ih p))⟩
end WitnessTree
end EffectiveReceipts.Receipt
