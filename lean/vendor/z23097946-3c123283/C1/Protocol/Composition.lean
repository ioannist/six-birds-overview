import C1.Protocol.Refinement

/-! The full source law is conditional on the reached prefix. The actual-stage
histogram holds for EVERY ready clock/account, which permits its use along the
actual unfolding without resetting those fields. Finite products/sums do not
assume that unrelated marginal laws determine a coupling. -/
namespace C1.Protocol.Composition
open C1 Weighted Model Refinement LadderCompose
open scoped BigOperators

 def actualKernel (mode : Mode) (ph : Phase) (tick : Nat)
    (used : List Execution.Key) (work completed : Nat) : StochasticKernel Packet Packet where
  val:=fun a y=>
    ((∑ t:Fin (total (Model.row mode ph a).cells),
      if projectResult a (call (config mode) (response t.val)
        (embed a tick used work completed) ph a.message)=y then 1 else 0 : Nat):Rat)
        /total (Model.row mode ph a).cells
  nonnegative:=by
    intro a y
    rw [C1_T4_actual_stage_histogram]
    exact (Model.kernel mode ph).nonnegative a y
  row_mass_one:=by
    intro a
    simp only [rowMass]
    simp_rw [C1_T4_actual_stage_histogram]
    exact (Model.kernel mode ph).row_mass_one a

 theorem C1_T4_actual_kernel (mode : Mode) (ph : Phase) (tick : Nat)
    (used : List Execution.Key) (work completed : Nat) :
    actualKernel mode ph tick used work completed=Model.kernel mode ph := by
  apply Channels.stochastic_ext
  intro a y
  exact C1_T4_actual_stage_histogram mode ph a y tick used work completed

/-- Metadata comes from the reached path; the law must not require a common
clock or empty source account to identify the actual state/output distribution. -/
structure LocalLawQuery where
  phase : Phase
  before : Packet
  after : Packet
  tick : Nat
  used : List Execution.Key
  work : Nat
  completed : Nat

 def actualWeight (mode : Mode) (q : LocalLawQuery) : Rat :=
   actualKernel mode q.phase q.tick q.used q.work q.completed q.before q.after
 def declaredWeight (mode : Mode) (q : LocalLawQuery) : Rat :=
   Model.kernel mode q.phase q.before q.after

 theorem C1_T4_all_prefix_weights (mode : Mode) (qs : List LocalLawQuery) :
    (qs.map (actualWeight mode)).prod=(qs.map (declaredWeight mode)).prod := by
  have h:actualWeight mode=declaredWeight mode := by
    funext q
    simp [actualWeight,declaredWeight,C1_T4_actual_kernel]
  rw [h]

/-- Local conditional factors have to describe this reached prefix. This theorem
compares them, and does not infer the premise from globally uniform marginals. -/
 theorem C1_T4_conditional_path (mode : Mode) (qs : List LocalLawQuery)
    (conditional : LocalLawQuery → Rat)
    (law : ∀ q∈qs,conditional q=actualWeight mode q) :
    (qs.map conditional).prod=(qs.map (declaredWeight mode)).prod := by
  calc
    _=(qs.map (actualWeight mode)).prod := by
      congr 1
      exact List.map_congr_left law
    _=_:=C1_T4_all_prefix_weights mode qs

/-- P4's actual associative algebra; intermediate Packet includes hidden mode,
controller phase and faults. This is not public-bit Markov lumpability. -/
 theorem C1_T4_kernel_chain_append (mode : Mode) (a b : List Phase) :
    Model.chain mode (a++b)=StochasticKernel.comp (Model.chain mode a) (Model.chain mode b) := by
  apply Channels.stochastic_ext
  intro x z
  induction a generalizing x with
  | nil=>simp [Model.chain,StochasticKernel.comp,StochasticKernel.identity,kernelComp,identityKernel]
  | cons ph ps ih=>
    simp only [List.cons_append,Model.chain,StochasticKernel.comp_val,kernelComp]
    simp_rw [ih]
    simp only [StochasticKernel.comp_val,kernelComp]
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

/-- A supplied rational initial distribution, including correlation, is used
as a whole. No independence of its component marginals is assumed. -/
 def initializedLaw (μ : StochasticKernel Unit Packet) (mode : Mode) (phases : List Phase) :
    StochasticKernel Unit Packet := StochasticKernel.comp μ (Model.chain mode phases)

 theorem C1_T4_initialized_normalization (μ : StochasticKernel Unit Packet)
    (mode : Mode) (phases : List Phase) : rowMass (initializedLaw μ mode phases ())=1 :=
  (initializedLaw μ mode phases).row_mass_one ()

 def withRequest (r : Fin 2) (a : Packet) : Packet := {a with message:=r}
 def resetRequest (r : Fin 2) : StochasticKernel Packet Packet :=
    Weighted.Row.kernel (fun a=>Weighted.Row.point (withRequest r a))
 def exchangeKernel (mode : Mode) (r : Fin 2) : StochasticKernel Packet Packet :=
    StochasticKernel.comp (resetRequest r) (Model.roundKernel mode)
 def wordKernel (mode : Mode) : List (Fin 2) → StochasticKernel Packet Packet
  | []=>StochasticKernel.identity
  | r::rs=>StochasticKernel.comp (exchangeKernel mode r) (wordKernel mode rs)

 theorem C1_T4_all_word_normalization (mode : Mode) (rs : List (Fin 2)) (a : Packet) :
    rowMass (wordKernel mode rs a)=1 := (wordKernel mode rs).row_mass_one a

 theorem C1_T4_word_recursion (mode : Mode) (r : Fin 2) (rs : List (Fin 2)) (a b : Packet) :
    wordKernel mode (r::rs) a b=∑ c,exchangeKernel mode r a c*wordKernel mode rs c b := by
  change StochasticKernel.comp (exchangeKernel mode r) (wordKernel mode rs) a b = _
  rw [StochasticKernel.comp_val]
  rfl

/-- A finite observation language; no infinite-path or temporal-logic completeness
claim. Truth of a sample formula is distinct from its law probability. -/
inductive Formula where
  | truth
  | observed (value : Fin 2)
  | failed
  | not (p : Formula)
  | and (p q : Formula)

 def holds : Formula → Packet → Prop
  | .truth,_=>True
  | .observed b,a=>Model.observe a=some b
  | .failed,a=>a.fault.isSome=true
  | .not p,a=>¬holds p a
  | .and p q,a=>holds p a ∧ holds q a
 noncomputable instance (p : Formula) (a : Packet) : Decidable (holds p a) := by
   induction p <;> simp only [holds] <;> infer_instance

 noncomputable def formulaProbability (K : StochasticKernel Unit Packet) (p : Formula) : Rat :=
   ∑ a,if holds p a then K () a else 0

 theorem C1_T4_formula_law (K L : StochasticKernel Unit Packet)
    (sameLaw : ∀ a,K () a=L () a) (p : Formula) :
    formulaProbability K p=formulaProbability L p := by
  simp only [formulaProbability]
  simp_rw [sameLaw]

/-- General support-wise handoff: sender property actually supplies recipient
assumption; merely possessing two conditional contracts is insufficient. -/
 theorem C1_T4_assume_guarantee {A B : Type} (μ : FiniteLaw.Law A)
    (K : A → FiniteLaw.Law B) (senderGuarantee receiverAssumption : A → Prop)
    (receiverGuarantee : A → B → Prop)
    (hSender : FiniteLaw.Every μ senderGuarantee)
    (bridge : ∀ a,senderGuarantee a → receiverAssumption a)
    (hReceiver : ∀ a,receiverAssumption a → FiniteLaw.Every (K a) (receiverGuarantee a)) :
    FiniteLaw.Every (FiniteLaw.bind μ K)
      (fun b=>∃ a,receiverAssumption a ∧ receiverGuarantee a b) := by
  apply FiniteLaw.C1_T4_support_discharge
  · exact FiniteLaw.support_mono μ senderGuarantee receiverAssumption hSender bridge
  · exact hReceiver

end C1.Protocol.Composition
