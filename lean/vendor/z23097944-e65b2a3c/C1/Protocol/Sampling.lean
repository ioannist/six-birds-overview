import C1.Protocol.Composition

/-! Algebraic bridge between the conditional kernel convolution and the literal
finite-ticket round. Finite sums are reduced through stored rows, not by
expanding the entire product state space at every stage. -/
namespace C1.Protocol.Sampling
open C1 Weighted Mediation Model LadderCompose
open scoped BigOperators

 def weightedTest (xs : Weighted.Cells α) (f : α → Rat) : Rat :=
   (xs.map (fun a=>(a.2:Rat)*f a.1)).sum

 theorem weight_test [Fintype α] [DecidableEq α] (xs : Weighted.Cells α) (f : α → Rat) :
    (∑ a,(Weighted.weight a xs:Rat)*f a)=weightedTest xs f := by
  induction xs with
  | nil=>simp [Weighted.weight,weightedTest]
  | cons p ps ih=>
    rcases p with ⟨a,n⟩
    simp only [Weighted.weight,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [ih]
    simp [weightedTest,ite_mul]

 theorem row_test [Fintype α] [DecidableEq α] (r : Weighted.Row α) (f : α → Rat) :
    (∑ a,r.law a*f a)=weightedTest r.cells f/total r.cells := by
  simp only [Weighted.Row.law,div_mul_eq_mul_div,← Finset.sum_div]
  rw [weight_test]

 theorem map_test (xs : Weighted.Cells α) (g : α → β) (f : β → Rat) :
    weightedTest (mapCells g xs) f=weightedTest xs (fun a=>f (g a)) := by
  simp [weightedTest,mapCells,List.map_map,Function.comp_def]

 theorem composed_test [Fintype A] [Fintype B] [Fintype C]
    (K : StochasticKernel A B) (L : StochasticKernel B C) (a : A) (f : C → Rat) :
    (∑ c,StochasticKernel.comp K L a c*f c)=∑ b,K a b*(∑ c,L b c*f c) := by
  simp only [StochasticKernel.comp_val,kernelComp,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finset.mul_sum,mul_assoc]

 theorem identity_test [Fintype A] [DecidableEq A] (a : A) (f : A → Rat) :
    (∑ b,StochasticKernel.identity a b*f b)=f a := by
  simp [StochasticKernel.identity,identityKernel,ite_mul]

 theorem stage_expectation (mode : Mode) (ph : Phase) (a : Packet) (f : Packet → Rat) :
    (∑ y,Model.kernel mode ph a y*f y)=
      (∑ t : Fin (total (Model.row mode ph a).cells),f (Model.choose mode ph a t.val)) /
        total (Model.row mode ph a).cells := by
  simp_rw [← Model.C1_T4_stage_histogram]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [eq_comm]

theorem encode_total : ∀ mode a,
    total (Model.row mode .encode a).cells=1 := by native_decide
 theorem backward_total : ∀ mode a,
    total (Model.row mode .backward a).cells=1 := by native_decide
 theorem ack_total : ∀ mode a,
    total (Model.row mode .ack a).cells=1 := by native_decide
 theorem forward_total_unstopped : ∀ mode a, a.fault.isSome=false →
    total (Model.row mode .forward a).cells=bridgeDenom mode := by native_decide
 theorem plant_total_unstopped : ∀ mode a, a.fault.isSome=false →
    total (Model.row mode .plant a).cells=4 := by native_decide

 theorem expectation_one (mode : Mode) (ph : Phase) (a : Packet) (f : Packet → Rat)
    (h : total (Model.row mode ph a).cells=1) :
    (∑ y,Model.kernel mode ph a y*f y)=f (Model.choose mode ph a 0) := by
  rw [stage_expectation,h]
  simp

  theorem expectation_fixed (mode : Mode) (ph : Phase) (a : Packet) (f : Packet → Rat)
    (d : Nat) (h : total (Model.row mode ph a).cells=d) :
    (∑ y,Model.kernel mode ph a y*f y)=
      (∑ t:Fin d,f (Model.choose mode ph a t.val))/d := by
  subst d
  exact stage_expectation mode ph a f

 theorem forward_expectation (mode : Mode) (a : Packet) (f : Packet → Rat) :
    (∑ y,Model.kernel mode .forward a y*f y)=
      (∑ b:Fin (bridgeDenom mode),f (Model.choose mode .forward a b.val))/bridgeDenom mode := by
  by_cases h : a.fault.isSome=true
  · rw [stage_expectation]
    have hr : Model.row mode .forward a=Weighted.Row.point a := by simp [Model.row,h]
    rw [hr]
    cases mode <;> simp [Model.choose,h,Weighted.Row.point,Weighted.total,bridgeDenom]
  · exact expectation_fixed mode .forward a f (bridgeDenom mode)
      (forward_total_unstopped mode a (by simpa using h))

 theorem plant_expectation (mode : Mode) (a : Packet) (f : Packet → Rat) :
    (∑ y,Model.kernel mode .plant a y*f y)=
      (∑ t:Fin 4,f (Model.choose mode .plant a t.val))/4 := by
  by_cases h : a.fault.isSome=true
  · rw [stage_expectation]
    have hr : Model.row mode .plant a=Weighted.Row.point a := by simp [Model.row,h]
    rw [hr]
    simp [Model.choose,h,Weighted.Row.point,Weighted.total]
  · exact expectation_fixed mode .plant a f 4
      (plant_total_unstopped mode a (by simpa using h))

/-- Two fresh conditional ticket choices; erased branches ignore later tickets
and their unused probability sums to one. This is not an independence inference
from source labels. -/
 theorem C1_T4_round_expectation (mode : Mode) (cs : Fin 8) (ps : Fin 4)
    (r : Fin 2) (f : Packet → Rat) :
    (∑ y,roundKernel mode (source cs ps r) y*f y)=
      (∑ b:Fin (bridgeDenom mode),∑ t:Fin 4,
        f (selectedRound mode (source cs ps r) b t))/(bridgeDenom mode*4) := by
  simp only [roundKernel,chain,stages,composed_test,identity_test]
  rw [expectation_one mode .encode _ _ (encode_total mode _)]
  rw [forward_expectation]
  simp_rw [plant_expectation]
  simp_rw [expectation_one mode .backward _ _ (backward_total mode _)]
  simp_rw [expectation_one mode .ack _ _ (ack_total mode _)]
  simp only [selectedRound]
  rw [← Finset.sum_div]
  ring

 theorem C1_T4_round_ticket_law (mode : Mode) (cs : Fin 8) (ps : Fin 4)
    (r : Fin 2) (y : Packet) :
    roundKernel mode (source cs ps r) y =
      (∑ b:Fin (bridgeDenom mode),∑ t:Fin 4,
        if selectedRound mode (source cs ps r) b t=y then (1:Rat) else 0)/(bridgeDenom mode*4) := by
  have h:=C1_T4_round_expectation mode cs ps r (fun a=>if a=y then 1 else 0)
  simpa [mul_ite] using h

 theorem C1_T4_chance_is_composite (mode : Mode) (cs : Fin 8) (ps : Fin 4) (r : Fin 2) :
    (∑ y,if observe y=some r then roundKernel mode (source cs ps r) y else 0)=chance mode cs ps r := by
  have h:=C1_T4_round_expectation mode cs ps r (fun a=>if observe a=some r then 1 else 0)
  simpa [mul_ite,chance,Nat.cast_sum] using h

 theorem C1_T4_composed_noisy_bound (cs : Fin 8) (ps : Fin 4) (r : Fin 2)
    (ready : Laboratory.waiting cs=false) :
    (3:Rat)/8 ≤ ∑ y,if observe y=some r then roundKernel .noisy (source cs ps r) y else 0 := by
  rw [C1_T4_chance_is_composite]
  exact C1_T4_noisy_lower cs ps r ready

 theorem C1_T4_composed_clean_bound (cs : Fin 8) (ps : Fin 4) (r : Fin 2)
    (ready : Laboratory.waiting cs=false) :
    (1:Rat)/2 ≤ ∑ y,if observe y=some r then roundKernel .clean (source cs ps r) y else 0 := by
  rw [C1_T4_chance_is_composite]
  exact C1_T4_clean_lower cs ps r ready

end C1.Protocol.Sampling
