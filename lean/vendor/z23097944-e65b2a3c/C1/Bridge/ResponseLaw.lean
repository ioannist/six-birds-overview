import C1.Access.Law

namespace C1.Mediation
open C1 Access Execution LadderCompose
open scoped BigOperators

/-- An independently supplied finite provider-response law is pushed through the
ACTUAL gateway/selector/decoder, retaining every fault rather than conditioning
on success. The displayed projection retains mediator memory as well. -/
def responseLaw {R : Type} [Fintype R] (μ:StochasticKernel Unit R)
    (answer:R→Option Nat) (B:Stored n o m i) (ctx:Context) (allow:List Key)
    (z:Fin n) (a:Fin o) (tick:Nat) (used:List Key) :
    StochasticKernel Unit (Delivered (Fin n) (Fin i)) :=
  Access.push μ (fun r=>(invoke B ctx allow z a tick used (fun _ _=>answer r)).value)

 theorem C1_T2_response_law (R : Type) [Fintype R] (μ:StochasticKernel Unit R)
    (answer:R→Option Nat) (B:Stored n o m i) (ctx:Context) (allow:List Key)
    (z:Fin n) (a:Fin o) (tick:Nat) (used:List Key) (y:Delivered (Fin n) (Fin i)) :
    responseLaw μ answer B ctx allow z a tick used () y =
      ∑ r, μ () r * (if y=(invoke B ctx allow z a tick used (fun _ _=>answer r)).value then 1 else 0) :=
  Access.push_equation _ _ _

 theorem C1_T2_response_mass (R : Type) [Fintype R] (μ:StochasticKernel Unit R)
    (answer:R→Option Nat) (B:Stored n o m i) (ctx:Context) (allow:List Key)
    (z:Fin n) (a:Fin o) (tick:Nat) (used:List Key) :
    rowMass (responseLaw μ answer B ctx allow z a tick used ())=1 :=
  (responseLaw μ answer B ctx allow z a tick used).row_mass_one ()

/-- Exact per-event accounting is part of the invocation definition, not an
unconnected cost label. The right-map cost depends on the actual selected point. -/
 theorem C1_T2_decoder_work (T:RawTable n o m i) (z:Fin n) (p:Fin m) :
    (decodeProbe T (z,.inr p)).2=p.val+1 := by
  simp [decodeProbe]
 theorem C1_T2_refusal_decoder_work (T:RawTable n o m i) (z:Fin n) (f:BridgeFault) :
    (decodeProbe T (z,.inl f)).2=0 := rfl
end C1.Mediation
