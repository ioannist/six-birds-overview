import EffectiveReceipts.Derivation

namespace EffectiveReceipts
universe u
variable {α : Type u}

def stage (G : RuleSystem α) (B : Set α) : Nat → Set α
  | 0 => B
  | n + 1 => advance G (stage G B n)

@[simp] theorem stage_zero (G : RuleSystem α) (B : Set α) : stage G B 0 = B := rfl
@[simp] theorem stage_succ (G : RuleSystem α) (B : Set α) (n : Nat) :
    stage G B (n+1) = advance G (stage G B n) := rfl

theorem stage_le_succ (G : RuleSystem α) (B : Set α) (n : Nat) :
    stage G B n ⊆ stage G B (n+1) := advance_extensive G _

theorem stage_mono (G : RuleSystem α) (B : Set α) {m n : Nat} (h : m ≤ n) :
    stage G B m ⊆ stage G B n := by
  induction h with
  | refl => exact fun _ hx => hx
  | @step n h ih => exact fun _ hx => stage_le_succ G B n (ih hx)

theorem stage_mono_data {G H : RuleSystem α} {B C : Set α}
    (hG : RulesLE G H) (hB : B ⊆ C) (n : Nat) : stage G B n ⊆ stage H C n := by
  induction n with
  | zero => exact hB
  | succ n ih =>
      intro r hr
      rcases hr with hr | ⟨F, hg, hp⟩
      · exact Or.inl (ih hr)
      · exact Or.inr ⟨F, hG F r hg, fun x hx => ih (hp x hx)⟩

theorem ProofTree.mem_stage_height {G : RuleSystem α} {B : Set α} {r : α}
    (d : ProofTree G B r) : r ∈ stage G B d.height := by
  induction d with
  | seed r hr => exact hr
  | rule F r hg children ih =>
      refine Or.inr ⟨F, hg, ?_⟩
      intro x hx
      exact stage_mono G B
        (Finset.le_sup (f := fun p => (children p).height)
          (Finset.mem_attach F ⟨x, hx⟩)) (ih ⟨x, hx⟩)

/-- A stage bound is exactly a finite proof-height bound. -/
theorem stage_iff_bounded_tree (G : RuleSystem α) (B : Set α) (n : Nat) (r : α) :
    r ∈ stage G B n ↔ ∃ d : ProofTree G B r, d.height ≤ n := by
  classical
  constructor
  · intro hr
    induction n generalizing r with
    | zero => exact ⟨ProofTree.seed r hr, Nat.le_refl 0⟩
    | succ n ih =>
        rcases hr with old | ⟨F, hg, hp⟩
        · obtain ⟨d, hd⟩ := ih r old
          exact ⟨d, Nat.le_trans hd (Nat.le_succ n)⟩
        · let children : (p : {x // x ∈ F}) → ProofTree G B p.val :=
            fun p => Classical.choose (ih p.val (hp p.val p.property))
          refine ⟨ProofTree.rule F r hg children, ?_⟩
          apply Nat.add_le_add_right _ 1
          apply Finset.sup_le
          intro p _
          exact Classical.choose_spec (ih p.val (hp p.val p.property))
  · rintro ⟨d, hd⟩
    exact stage_mono G B hd d.mem_stage_height

theorem derivable_iff_stage (G : RuleSystem α) (B : Set α) (r : α) :
    Derivable G B r ↔ ∃ n, r ∈ stage G B n := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.height, d.mem_stage_height⟩
  · rintro ⟨n, hn⟩
    obtain ⟨d, _⟩ := (stage_iff_bounded_tree G B n r).mp hn
    exact ⟨d⟩

/-- The first plateau is final; no finite-carrier hypothesis is needed. -/
theorem stage_plateau_final (G : RuleSystem α) (B : Set α) (n : Nat)
    (h : stage G B (n+1) = stage G B n) (k : Nat) :
    stage G B (n+k) = stage G B n := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        stage G B (n + (k+1)) = advance G (stage G B (n+k)) := rfl
        _ = advance G (stage G B n) := congrArg (advance G) ih
        _ = stage G B n := h

end EffectiveReceipts
