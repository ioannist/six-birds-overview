import EffectiveReceipts.Rules

/-! Ordinary proof-relevant finite trees. Rule and seed membership remain
propositions here; effective positive witnesses are constructed in Phase 2,
and source/version/history enrichment is deliberately left to Phase 3. -/
namespace EffectiveReceipts
universe u
variable {α : Type u}

inductive ProofTree (G : RuleSystem α) (B : Set α) : α → Type u where
  | seed (r : α) (given : r ∈ B) : ProofTree G B r
  | rule (F : Finset α) (r : α) (allowed : G F r)
      (children : (p : {x // x ∈ F}) → ProofTree G B p.val) : ProofTree G B r

/-- Erasure to a proposition; this does not erase a recorded execution history,
because no external execution history has yet been supplied. -/
def Derivable (G : RuleSystem α) (B : Set α) (r : α) : Prop :=
  Nonempty (ProofTree G B r)

namespace ProofTree
variable {G H : RuleSystem α} {B C : Set α}

def height : {r : α} → ProofTree G B r → Nat
  | _, .seed _ _ => 0
  | _, .rule F _ _ children => F.attach.sup (fun p => height (children p)) + 1

/-- Construct a tree under pointwise enlarged rules and seeds. -/
def transport (hG : RulesLE G H) (hB : B ⊆ C) :
    {r : α} → ProofTree G B r → ProofTree H C r
  | _, .seed r hr => .seed r (hB hr)
  | _, .rule F r hg children =>
      .rule F r (hG F r hg) (fun p => transport hG hB (children p))

theorem sound_in_closed {r : α} (d : ProofTree G B r)
    {X : Set α} (hB : B ⊆ X) (hX : RuleClosed G X) : r ∈ X := by
  induction d with
  | seed r hr => exact hB hr
  | rule F r hg children ih =>
      exact hX F r hg (fun x hx => ih ⟨x, hx⟩)

end ProofTree

theorem derivable_seed {G : RuleSystem α} {B : Set α} {r : α} (h : r ∈ B) :
    Derivable G B r := ⟨ProofTree.seed r h⟩

/-- Only this Prop-to-data existence bridge uses classical witness choice.
The tree operations on supplied proofs are computational definitions. -/
theorem derivable_rule {G : RuleSystem α} {B : Set α} (F : Finset α) (r : α)
    (hG : G F r) (hp : ∀ x ∈ F, Derivable G B x) : Derivable G B r := by
  classical
  exact ⟨ProofTree.rule F r hG (fun p => Classical.choice (hp p.val p.property))⟩

theorem derivable_mono {G H : RuleSystem α} {B C : Set α}
    (hG : RulesLE G H) (hB : B ⊆ C) {r : α}
    (h : Derivable G B r) : Derivable H C r := by
  rcases h with ⟨d⟩
  exact ⟨d.transport hG hB⟩

end EffectiveReceipts
