universe u

namespace ClosureLean

class Monoid (α : Type u) extends Mul α, One α where
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  mul_one : ∀ a : α, a * 1 = a

theorem q_mul_u_idempotent_of_u_mul_q_eq_one
    {α : Type u} [Monoid α]
    (Q U : α)
    (h : U * Q = 1) :
    (Q * U) * (Q * U) = Q * U := by
  have h_assoc1 : (Q * U) * (Q * U) = Q * (U * (Q * U)) := by
    exact Monoid.mul_assoc Q U (Q * U)
  have h_assoc2 : U * (Q * U) = (U * Q) * U := by
    exact (Monoid.mul_assoc U Q U).symm
  calc
    (Q * U) * (Q * U) = Q * (U * (Q * U)) := by
      exact h_assoc1
    _ = Q * ((U * Q) * U) := by
      rw [h_assoc2]
    _ = Q * (1 * U) := by
      rw [h]
    _ = Q * U := by
      rw [Monoid.one_mul]

theorem idempotent_of_retraction
    {α : Type u} [Monoid α]
    (Q U : α)
    (h : U * Q = 1) :
    let C := Q * U
    C * C = C := by
  dsimp
  exact q_mul_u_idempotent_of_u_mul_q_eq_one Q U h

end ClosureLean
