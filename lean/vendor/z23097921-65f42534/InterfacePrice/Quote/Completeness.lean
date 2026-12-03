import InterfacePrice.Quote.Pareto

/-!
# InterfacePrice.Quote.Completeness

Proof-bearing completeness and incompleteness for finite quote catalogs.
-/

universe u

namespace InterfacePrice

variable {Candidate Package : Type u}

/-- A declared semantic universe of candidates relative to one family regime. -/
structure CandidateUniverse (Candidate : Type u) where
  universeId : String
  SemanticallyAdmissible : Candidate → Prop

/-- Proof that every semantically admissible candidate is in the declared
finite catalog. -/
structure CandidateCompletenessCertificate
    (candidateUniverse : CandidateUniverse Candidate)
    (declared : List Candidate) where
  certificateId : String
  all_semantic_listed :
    ∀ candidate, candidateUniverse.SemanticallyAdmissible candidate →
      candidate ∈ declared

/-- Explicit semantically admissible candidate omitted from the catalog. -/
structure CandidateIncompletenessWitness
    (candidateUniverse : CandidateUniverse Candidate)
    (declared : List Candidate) where
  witnessId : String
  omitted : Candidate
  semantic : candidateUniverse.SemanticallyAdmissible omitted
  notListed : omitted ∉ declared

/-- The proof-bearing refinement of the Phase-0 status tag. -/
inductive CandidateCompletenessEvidence
    (candidateUniverse : CandidateUniverse Candidate)
    (declared : List Candidate) where
  | notClaimed
  | complete (certificate : CandidateCompletenessCertificate candidateUniverse declared)
  | incomplete (witness : CandidateIncompletenessWitness candidateUniverse declared)

namespace CandidateCompletenessEvidence

def toStatus
    {candidateUniverse : CandidateUniverse Candidate}
    {declared : List Candidate} :
    CandidateCompletenessEvidence candidateUniverse declared →
      Registry.CandidateCompletenessStatus
  | .notClaimed => .notClaimedComplete
  | .complete certificate => .certifiedComplete certificate.certificateId
  | .incomplete witness => .certifiedIncomplete witness.witnessId

end CandidateCompletenessEvidence



/-- The declared equivalence under which a semantic candidate counts as
represented by a catalog entry.  Phase 1 normally uses exact structural-cost
profile equivalence inside one frozen goal and scope, but the policy is kept
explicit because later repair families may quotient implementation details. -/
structure CandidateRepresentationPolicy (Candidate : Type u) where
  policyId : String
  Equivalent : Candidate → Candidate → Prop

/-- Proof-bearing semantic completeness up to the declared representation
policy, rather than only literal list membership. -/
structure CandidateClassCompletenessCertificate
    (candidateUniverse : CandidateUniverse Candidate)
    (policy : CandidateRepresentationPolicy Candidate)
    (declared : List Candidate) where
  certificateId : String
  every_semantic_represented :
    ∀ candidate, candidateUniverse.SemanticallyAdmissible candidate →
      ∃ represented, represented ∈ declared ∧
        policy.Equivalent candidate represented

/-- Explicit semantic candidate whose representation class is absent. -/
structure CandidateClassIncompletenessWitness
    (candidateUniverse : CandidateUniverse Candidate)
    (policy : CandidateRepresentationPolicy Candidate)
    (declared : List Candidate) where
  witnessId : String
  omitted : Candidate
  semantic : candidateUniverse.SemanticallyAdmissible omitted
  noRepresentative :
    ∀ represented, represented ∈ declared →
      ¬ policy.Equivalent omitted represented

/-- A class-level completeness certificate and incompleteness witness cannot
coexist for the same frozen universe, catalog, and representation policy. -/
theorem class_complete_excludes_incomplete
    (complete : CandidateClassCompletenessCertificate candidateUniverse policy declared)
    (incomplete : CandidateClassIncompletenessWitness candidateUniverse policy declared) :
    False := by
  rcases complete.every_semantic_represented
      incomplete.omitted incomplete.semantic with
    ⟨represented, hListed, hEquivalent⟩
  exact incomplete.noRepresentative represented hListed hEquivalent

/-- Exact candidate identity is the strongest default representation policy. -/
def exactCandidateRepresentationPolicy (Candidate : Type u) :
    CandidateRepresentationPolicy Candidate where
  policyId := "exact-candidate-identity"
  Equivalent := Eq

/-- Evidence attached to one family, with exact agreement between proof-bearing
evidence and the public registry tag. -/
structure CandidateFamilyCompletenessReceipt
    (family : CandidateFamilyContract Package)
    (candidateUniverse : CandidateUniverse (InterfaceCandidate Package)) where
  evidence : CandidateCompletenessEvidence candidateUniverse family.candidates
  statusMatches : family.completenessStatus = evidence.toStatus

/-- A complete certificate turns a declared-family claim into a claim over the
frozen semantic candidate universe. -/
theorem completeCertificate_lists_every_semantic
    (certificate : CandidateCompletenessCertificate candidateUniverse declared)
    {candidate : Candidate}
    (hSemantic : candidateUniverse.SemanticallyAdmissible candidate) :
    candidate ∈ declared :=
  certificate.all_semantic_listed candidate hSemantic

/-- An incomplete witness proves that catalog closure is not semantic
completeness. -/
theorem incompleteWitness_exhibits_omitted_candidate
    (witness : CandidateIncompletenessWitness candidateUniverse declared) :
    ∃ candidate, candidateUniverse.SemanticallyAdmissible candidate ∧
      candidate ∉ declared :=
  ⟨witness.omitted, witness.semantic, witness.notListed⟩

/-- Completeness and certified incompleteness cannot both hold for the same
frozen universe and catalog. -/
theorem complete_excludes_incomplete
    (complete : CandidateCompletenessCertificate candidateUniverse declared)
    (incomplete : CandidateIncompletenessWitness candidateUniverse declared) : False :=
  incomplete.notListed
    (complete.all_semantic_listed incomplete.omitted incomplete.semantic)

/-- A public claim that a quote is global relative to a declared semantic
universe must carry both a quote member and proof-bearing completeness. -/
structure GlobalStructuralQuoteClaim
    (family : CandidateFamilyContract Package)
    (candidateUniverse : CandidateUniverse (InterfaceCandidate Package)) where
  selectedMinimal : StructuralInterfaceQuote family
  completeness : CandidateFamilyCompletenessReceipt family candidateUniverse

/-- Completeness status remains attached to every global quote claim. -/
theorem globalStructuralQuoteClaim_carries_completeness
    (claim : GlobalStructuralQuoteClaim family candidateUniverse) :
    family.completenessStatus = claim.completeness.evidence.toStatus :=
  claim.completeness.statusMatches



/-- The quote remains indexed by its complete family contract, so the public
completeness status is never dropped by Pareto minimization. -/
def structuralQuoteCompletenessStatus
    (family : CandidateFamilyContract Package) :
    Registry.CandidateCompletenessStatus :=
  family.completenessStatus

@[simp] theorem structuralQuote_carries_family_completeness_status
    (family : CandidateFamilyContract Package) :
    structuralQuoteCompletenessStatus family = family.completenessStatus :=
  rfl

end InterfacePrice
