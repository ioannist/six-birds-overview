import EffectiveReceipts.Support.Actual

namespace EffectiveReceipts.Support
variable {α : Type*} [DecidableEq α]

/-- Minimal AVAILABLE support, relative to one fixed feasible predicate. -/
def Minimal (feasible : Finset α → Prop) (S : Finset α) : Prop :=
  feasible S ∧ ∀T,T⊆S → feasible T → S⊆T

theorem minimal_antichain {feasible : Finset α → Prop} {S T}
    (hS:Minimal feasible S) (hT:Minimal feasible T) (hST:S⊆T) : S=T :=
  Finset.Subset.antisymm hST (hT.2 S hST hS.1)

/-- Classical finite selection does not assert that feasible is decidable. -/
theorem minimal_subset {feasible : Finset α → Prop} {S} (hS:feasible S) :
    ∃T,T⊆S ∧ Minimal feasible T := by
  classical
  have ex : ∃n,∃T:Finset α,T⊆S ∧ feasible T ∧ T.card=n := ⟨S.card,S,Finset.Subset.refl S,hS,rfl⟩
  obtain ⟨T,hTS,hT,hcard⟩ := Nat.find_spec ex
  refine ⟨T,hTS,hT,?_⟩
  intro U hUT hU
  have hUS := Finset.Subset.trans hUT hTS
  have hmin : Nat.find ex≤U.card := Nat.find_min' ex ⟨U,hUS,hU,rfl⟩
  have hTU : T.card≤U.card := by omega
  have he : U=T := Finset.eq_of_subset_of_card_le hUT hTU
  simpa only [he] using (Finset.Subset.refl T)

/-- For an actual receipt, a minimal available subset has a realizing receipt
with EXACT relative support, not just a larger ghost allowance. -/
theorem minimal_is_realized {G B W} (P : @Receipt.SourcingPolicy G B W) {r S}
    (hm:Minimal (Feasible P r) S) :
    ∃d:Receipt.ReceiptDerivation P r,relative d=S := by
  obtain ⟨d,hd⟩ := hm.1
  have hself : Feasible P r (relative d) := ⟨d,Finset.Subset.refl _⟩
  exact ⟨d,Finset.Subset.antisymm hd (hm.2 _ hd hself)⟩
end EffectiveReceipts.Support
