import SPT.TwoStageMemory

namespace SPT

open Matrix
universe u v w
variable {A : Type u} {I : Type v}

/-- The adopted main contract, for the ACTUAL shared memory kernel and two
    supported empirical stages. All fields are conclusions constructed by
    finite_markov_composite_compilation from stochastic source data alone.
    Observations occur before the word and after each completed operation.
    The intermediate first stage and full hidden physical KL are not source
    observation boundaries or claimed preserved audits. -/
structure CompositeCompilation [Fintype A] [Nonempty A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P)
    (packages : I → Matrix A A ℝ) (hE : ∀ j, Stochastic (packages j)) : Prop where
  stateCount : Fintype.card (A × A) = Fintype.card A ^ 2
  autonomousStochastic : Stochastic (memoryKernel P)
  encodingSection : lensMatrix (memoryEncode (A := A)) * lensMatrix (memoryReadout (A := A)) = 1
  prototypeStochastic : ∀ j, Stochastic (memoryTwoPrototype (packages j))
  prototypeSupport : ∀ j a z, Prod.snd z ≠ a → memoryTwoPrototype (packages j) a z = 0
  resetPrototypeSupport : ∀ a : A, Prod.snd (memoryEncode a) = a
  stagesStochastic : ∀ j, Stochastic (memoryTwoFirst P (packages j)) ∧
    Stochastic (memoryTwoSecond P)
  empiricalStages : ∀ j, memoryTwoPackage P (packages j) =
    (memoryKernel P ^ 1 * lensMatrix (Prod.snd : A × A → A) * memoryTwoPrototype (packages j)) *
    (memoryKernel P ^ 1 * lensMatrix (Prod.snd : A × A → A) * lensMatrix memoryEncode)
  packagesIdempotent : ∀ j, memoryTwoPackage P (packages j) * memoryTwoPackage P (packages j) =
    memoryTwoPackage P (packages j)
  sourceObjectsStable : ∀ j, Idempotent (stochasticLawMap (packages j) (hE j))
  targetObjectsStable : ∀ j, Idempotent (stochasticLawMap (memoryTwoPackage P (packages j))
    (memoryTwoPackage_stochastic P (packages j) hP (hE j)))
  refinementReturn : ∀ (B D : Type w) (fine : A → B) (coarse : A → D) (g : B → D),
    coarse = g ∘ fine ↔ coarse ∘ memoryReadout = g ∘ (fine ∘ memoryReadout)
  encodeRespecting : ∀ j, PackagingRespecting (stochasticLawMap (packages j) (hE j))
    (stochasticLawMap (memoryTwoPackage P (packages j))
      (memoryTwoPackage_stochastic P (packages j) hP (hE j)))
    (stochasticLawMap (lensMatrix (memoryEncode (A := A))) (lensMatrix_stochastic _))
  readoutRespecting : ∀ j, PackagingRespecting
    (stochasticLawMap (memoryTwoPackage P (packages j))
      (memoryTwoPackage_stochastic P (packages j) hP (hE j)))
    (stochasticLawMap (packages j) (hE j))
    (stochasticLawMap (lensMatrix (memoryReadout (A := A))) (lensMatrix_stochastic _))
  probabilityQuotients : ∀ j,
    ∃ q : Quotient (packSetoid (stochasticLawMap (packages j) (hE j))) ≃
      Quotient (packSetoid (stochasticLawMap (memoryTwoPackage P (packages j))
        (memoryTwoPackage_stochastic P (packages j) hP (hE j)))),
      (∀ μ, q (Quotient.mk _ μ) = Quotient.mk _
        (stochasticLawMap (lensMatrix (memoryEncode (A := A))) (lensMatrix_stochastic _) μ)) ∧
      (∀ ν, q.symm (Quotient.mk _ ν) = Quotient.mk _
        (stochasticLawMap (lensMatrix (memoryReadout (A := A))) (lensMatrix_stochastic _) ν))
  wordReadout : ∀ word : List (Option I),
    (word.map (memoryTwoTargetGenerator P packages)).prod * lensMatrix memoryReadout =
      lensMatrix memoryReadout * (word.map (memoryTwoSourceGenerator P packages)).prod
  canonicalWordReturn : ∀ word : List (Option I),
    lensMatrix (memoryEncode (A := A)) * (word.map (memoryTwoTargetGenerator P packages)).prod *
      memoryTwoPackage P (1 : Matrix A A ℝ) =
        (word.map (memoryTwoSourceGenerator P packages)).prod * lensMatrix memoryEncode
  observedPaths : ∀ (B : Type w) [Fintype B] [DecidableEq B] (f : A → B)
    (ρ : A → ℝ) (word : List (Option I)),
    finitePush (pathLens (f ∘ memoryReadout) (word.length + 1))
      (operatorPathWeight (finitePush memoryEncode ρ) (memoryTwoTargetGenerator P packages) word) =
        finitePush (pathLens f (word.length + 1))
          (operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word)
  observedArrow : ∀ (B : Type w) [Fintype B] [DecidableEq B] (f : A → B)
    (ρ : A → ℝ) (word : List (Option I)),
    finitePathArrow (word.length + 1)
      (finitePush (pathLens (f ∘ memoryReadout) (word.length + 1))
        (operatorPathWeight (finitePush memoryEncode ρ) (memoryTwoTargetGenerator P packages) word)) =
      finitePathArrow (word.length + 1)
        (finitePush (pathLens f (word.length + 1))
          (operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word))
  probabilityPaths : ∀ (ρ : A → ℝ) (_hρ : ∀ a, 0 ≤ ρ a) (_hsum : (∑ a, ρ a) = 1)
    (word : List (Option I)),
    (∀ z, 0 ≤ operatorPathWeight (finitePush memoryEncode ρ)
      (memoryTwoTargetGenerator P packages) word z) ∧
    (∑ z, operatorPathWeight (finitePush memoryEncode ρ)
      (memoryTwoTargetGenerator P packages) word z) = 1 ∧
    (∀ a, 0 ≤ operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word a) ∧
    (∑ a, operatorPathWeight ρ (memoryTwoSourceGenerator P packages) word a) = 1

/-- MAIN COMPILATION THEOREM. Any finite nonempty stochastic source and any
    admitted family of stochastic exact idempotents have the adopted common-
    kernel two-stage representation. No finite/countable hypothesis on I.
    Input premises concern only the actual SOURCE matrices; every target
    certificate field, including whole probability quotients and actual paths,
    is derived from the explicit empirical construction. -/
theorem finite_markov_composite_compilation [Fintype A] [Nonempty A] [DecidableEq A]
    (P : Matrix A A ℝ) (hP : Stochastic P)
    (packages : I → Matrix A A ℝ) (hE : ∀ j, Stochastic (packages j))
    (hid : ∀ j, packages j * packages j = packages j) :
    CompositeCompilation.{u,v,w} P hP packages hE := by
  refine {
    stateCount := by simp [Fintype.card_prod,pow_two]
    autonomousStochastic := memoryKernel_stochastic P hP
    encodingSection := memoryEncode_readout_matrix
    prototypeStochastic := fun j => memoryTwoPrototype_stochastic _ (hE j)
    prototypeSupport := fun j => memoryTwoPrototype_supported _
    resetPrototypeSupport := fun _ => rfl
    stagesStochastic := fun j => ⟨memoryTwoFirst_stochastic P _ hP (hE j),
      memoryTwoSecond_stochastic P hP⟩
    empiricalStages := fun _ => rfl
    packagesIdempotent := fun j => memoryTwoPackage_idempotent P _ hP (hid j)
    sourceObjectsStable := fun j => stochasticLawMap_idempotent _ (hE j) (hid j)
    targetObjectsStable := fun j => stochasticLawMap_idempotent _
      (memoryTwoPackage_stochastic P _ hP (hE j)) (memoryTwoPackage_idempotent P _ hP (hid j))
    refinementReturn := fun _ _ fine coarse g => memory_lens_factorization_iff fine coarse g
    encodeRespecting := fun j => memoryTwoPackage_encode_respecting P _ hP (hE j)
    readoutRespecting := fun j => memoryTwoPackage_readout_respecting P _ hP (hE j)
    probabilityQuotients := fun j => memoryTwoPackage_probability_quotients P _ hP (hE j)
    wordReadout := memoryTwo_words_readout P hP packages
    canonicalWordReturn := memoryTwo_words_canonical_return P hP packages
    observedPaths := fun _ _ _ f ρ word => memoryTwo_operator_observed_path_law f ρ P hP packages word
    observedArrow := fun _ _ _ f ρ word => memoryTwo_operator_observed_path_arrow f ρ P hP packages word
    probabilityPaths := ?_
  }
  intro ρ hρ hsum word
  have hs := memoryTwoSourceGenerator_stochastic P hP packages hE
  have ht := memoryTwoTargetGenerator_stochastic P hP packages hE
  refine ⟨operatorPathWeight_nonneg _ _ (finitePush_nonneg _ hρ)
    (fun o => (ht o).1) word,?_,operatorPathWeight_nonneg _ _ hρ (fun o => (hs o).1) word,?_⟩
  · rw [operatorPathWeight_total _ _ ht,finitePush_total,hsum]
  · rw [operatorPathWeight_total _ _ hs,hsum]

end SPT
