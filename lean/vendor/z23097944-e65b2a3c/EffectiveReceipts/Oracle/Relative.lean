import EffectiveReceipts.Oracle.Semantics

namespace EffectiveReceipts.OracleCode
open Part

theorem sem_recursiveIn (A : Oracle) (p : Code) :
    RecursiveIn {characteristic A} (sem A p) := by
  induction p with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | ask => exact .oracle (characteristic A) (by simp)
  | pair f g hf hg => simpa [sem,Seq.seq] using RecursiveIn.pair hf hg
  | comp f g hf hg => exact RecursiveIn.comp hf hg
  | prec f g hf hg => exact RecursiveIn.prec hf hg
  | mu f hf => exact RecursiveIn.rfind hf

/-- Construct syntax by induction on a relative-recursion proof. This is an
existence theorem; uniform program transformations below are separate definitions. -/
theorem recursiveIn_has_code {A : Oracle} {f : Nat → Part Nat}
    (h : RecursiveIn {characteristic A} f) : ∃p : Code, sem A p=f := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | oracle g hg =>
      have : g=characteristic A := Set.mem_singleton_iff.mp hg
      exact ⟨.ask,by simpa [sem,characteristic] using this.symm⟩
  | pair hf hg ihf ihg =>
      rcases ihf with ⟨p,rfl⟩;rcases ihg with ⟨q,rfl⟩
      exact ⟨.pair p q,by funext n;simp [sem,Seq.seq]⟩
  | comp hf hg ihf ihg =>
      rcases ihf with ⟨p,rfl⟩;rcases ihg with ⟨q,rfl⟩;exact ⟨.comp p q,rfl⟩
  | prec hf hg ihf ihg =>
      rcases ihf with ⟨p,rfl⟩;rcases ihg with ⟨q,rfl⟩;exact ⟨.prec p q,rfl⟩
  | rfind hf ihf => rcases ihf with ⟨p,rfl⟩;exact ⟨.mu p,rfl⟩

theorem recursiveIn_iff_denotable (A : Oracle) (f : Nat → Part Nat) :
    RecursiveIn {characteristic A} f ↔ ∃p : Code, sem A p=f :=
  ⟨recursiveIn_has_code,fun ⟨p,h⟩ => h ▸ sem_recursiveIn A p⟩

/-- The pinned library lacks this general substitution lemma; constructor
induction proves it locally, with no oracle hidden inside an ordinary code. -/
theorem recursiveIn_substitution {O P : Set (Nat → Part Nat)} {f : Nat → Part Nat}
    (h : RecursiveIn O f) (hO : ∀g∈O, RecursiveIn P g) : RecursiveIn P f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hO g hg
  | pair hf hg ihf ihg => exact .pair ihf ihg
  | comp hf hg ihf ihg => exact .comp ihf ihg
  | prec hf hg ihf ihg => exact .prec ihf ihg
  | rfind hf ih => exact .rfind ih

theorem recursiveIn_mono {O P : Set (Nat → Part Nat)} {f : Nat → Part Nat}
    (h : RecursiveIn O f) (hOP : O⊆P) : RecursiveIn P f :=
  recursiveIn_substitution h (fun g hg => .oracle g (hOP hg))

end EffectiveReceipts.OracleCode
