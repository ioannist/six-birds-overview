import EffectiveReceipts.Landing.OneCall

/-! Function-level Lawvere diagonal. The effective bridge is a separate actual
Code construction in Effective.JumpStrictness; point-surjectivity is not assumed
of an enumeration of total functions. No compiler invocation is needed to read
or reuse these ordinary mathematical proofs. -/
namespace EffectiveReceipts.Diagonal

/-- Only the diagonal function has to be represented for this instance. -/
theorem represented_diagonal_fixed {I Y : Type*} (ev : I → I → Y)
    (neg : Y → Y) (a : I) (h : ∀ x, ev a x = neg (ev x x)) :
    neg (ev a a)=ev a a := (h a).symm

theorem lawvere {I Y : Type*} (ev : I → I → Y)
    (cover : ∀f : I→Y, ∃a, ∀x,ev a x=f x) (h : Y→Y) :
    ∃y,h y=y := by
  obtain ⟨a,ha⟩ := cover (fun x => h (ev x x))
  exact ⟨ev a a,represented_diagonal_fixed ev h a ha⟩

theorem lawvere_boundary {I : Type*} (ev : I → I → Bool) :
    ¬(∀f : I→Bool, ∃a, ∀x,ev a x=f x) := by
  intro h
  obtain ⟨b,hb⟩ := lawvere ev h Bool.not
  cases b <;> simp at hb

/-- This restricted instance explains exactly the effective obstruction:
closure under the one anti-diagonal suffices; no all-function-surjection premise
is needed in the relative halting proof. -/
theorem no_boolean_antidiagonal {I : Type*} (ev : I→I→Bool) :
    ¬∃ a, ∀ x, ev a x = ! (ev x x) := by
  rintro ⟨a,ha⟩
  cases he : ev a a with
  | false =>
      have h := ha a
      simp only [he, Bool.not_false] at h
      exact Bool.noConfusion h
  | true =>
      have h := ha a
      simp only [he, Bool.not_true] at h
      exact Bool.noConfusion h
end EffectiveReceipts.Diagonal
