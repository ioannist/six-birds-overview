import InterfacePrice.Quote.Pareto

namespace InterfacePrice

/-- Scalar candidate comparison is available only after supplying an explicit
policy.  It is not used to define the structural quote. -/
def scalarizedCandidateScore
    (policy : ScalarizationPolicy)
    (candidate : InterfaceCandidate Package) : Nat :=
  scalarizedScore policy candidate.cost

/-- IP-T1 scalar boundary, specialized to the structural profile. -/
theorem IP_T1_no_nat_scalar_preserves_and_reflects_structural_order
    (score : InterfaceCostProfile → Nat) :
    ¬ InterfaceCostProfile.NatScoreRepresentsDominance score :=
  InterfaceCostProfile.no_nat_score_represents_dominance score

end InterfacePrice
