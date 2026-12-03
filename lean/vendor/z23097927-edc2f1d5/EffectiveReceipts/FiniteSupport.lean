import EffectiveReceipts.Derivation

namespace EffectiveReceipts
universe u
variable {α : Type u} [DecidableEq α]

namespace ProofTree
variable {G : RuleSystem α} {B C : Set α}

/-- Finite seed dependence, not the origin of the rule relation. -/
def seedSupport : {r : α} → ProofTree G B r → Finset α
  | _, .seed r _ => {r}
  | _, .rule F _ _ children => F.attach.biUnion (fun p => seedSupport (children p))

theorem seedSupport_subset {r : α} (d : ProofTree G B r) :
    ∀ x ∈ d.seedSupport, x ∈ B := by
  induction d with
  | seed r hr =>
      intro x hx
      have : x = r := Finset.mem_singleton.mp hx
      simpa only [this] using hr
  | rule F r hg children ih =>
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
      exact ih p x hxp

/-- Rebuild this tree over any seed predicate containing its actual leaves. -/
noncomputable def rebase {r : α} (d : ProofTree G B r) :
    (∀ x ∈ d.seedSupport, x ∈ C) → ProofTree G C r := by
  induction d with
  | seed r hr =>
      intro h
      exact ProofTree.seed r (h r (Finset.mem_singleton_self r))
  | rule F r hg children ih =>
      intro h
      refine ProofTree.rule F r hg (fun p => ?_)
      exact ih p (fun x hx => h x (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach F p, hx⟩))

/-- The support finite set is produced by recursion, not a certificate field. -/
noncomputable def overSeedSupport {r : α} (d : ProofTree G B r) :
    ProofTree G (↑d.seedSupport : Set α) r := d.rebase (fun _ hx => hx)

end ProofTree

theorem derivation_finite_seed_support {G : RuleSystem α} {B : Set α} {r : α}
    (d : ProofTree G B r) :
    (∀ x ∈ d.seedSupport, x ∈ B) ∧
      Derivable G (↑d.seedSupport : Set α) r :=
  ⟨d.seedSupport_subset, ⟨d.overSeedSupport⟩⟩

theorem derivable_has_finite_seed_support {G : RuleSystem α} {B : Set α} {r : α}
    (h : Derivable G B r) :
    ∃ S : Finset α, (↑S : Set α) ⊆ B ∧ Derivable G (↑S : Set α) r := by
  rcases h with ⟨d⟩
  exact ⟨d.seedSupport, d.seedSupport_subset, ⟨d.overSeedSupport⟩⟩

end EffectiveReceipts
