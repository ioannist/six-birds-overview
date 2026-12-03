import SixBirdsSAU.Framework.RootSupport
import SixBirdsSAU.Framework.TraceBoundary

/-! Conditional trace applicability for the mathematical root-support theorem.
Acceptance alone supplies neither the reader law nor the ancestry law. -/
namespace SixBirdsSAU.Framework.RootSupport
open RootSaturation
variable {P : LowerProblemProfile} {p : P.Problem} {context : UpdateContext P p}

/-- The reader consumes each node's actual typed value. The two source
applicability laws supply original ancestry and lower representation of
visible operation reads. Acceptance alone does not supply either law. -/
theorem hidden_root_support {n : Nat} {F : NativeLowerProfile.Profile} {IB : Instrument}
    (data : TraceBoundary.Data n F IB) {Γ : NativeLowerProfile.Scope F}
    (scope : TraceBoundary.Scope data Γ) (binding : EndomapBinding context)
    (word : Word (Fin n))
    (reader : (node : Fin n) → data.Object node → context.State → context.State)
    (head : Expression) (multiplicity : Nat)
    (operation : context.State → context.State) (answer : Ans0 P p)
    (degree : head.degree = binding.arity * multiplicity)
    (selected : context.expression operation =
      head.evaluate (word.evaluate (fun node => reader node (data.object node))))
    (onto : Function.Surjective context.shadow) (saturated : ProfileSaturated P p)
    (returned : context.Desc operation answer) (passes : AnswerPasses P p answer)
    (ancestors : ∀ node ∈ word.support,
      TraceCut.Reach (TraceBoundary.graph data scope) node data.final)
    (visibleReads : ∀ node ∈ word.support, TraceBoundary.LowerVisible data scope node →
      ExactUpdateDescends context.shadow (reader node (data.object node))) :
    ∃ node ∈ word.support, TraceBoundary.Hidden data scope node ∧
      TraceCut.Reach (TraceBoundary.graph data scope) node data.final ∧
      ¬ ExactUpdateDescends context.shadow (reader node (data.object node)) := by
  obtain ⟨node, member, lacks⟩ := root_support_non_descent binding word
    (fun node => reader node (data.object node)) head multiplicity operation answer
    degree selected onto saturated returned passes
  have hidden : ¬ TraceBoundary.LowerVisible data scope node :=
    fun visible => lacks (visibleReads node member visible)
  exact ⟨node, member, TraceBoundary.hidden_of_not_visible data scope node hidden,
    ancestors node member, lacks⟩

end SixBirdsSAU.Framework.RootSupport
