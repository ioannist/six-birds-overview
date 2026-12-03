# B2: Capability searches (prior art, scooping question)

Run 2026-11-28 (PAPER_PLAN Track B, step B2). The question: does any work outside the SBT corpus already state SBT's central notions, possibly under other names?

**How the searches were run.**
- Engine: web search (standard mode, with "extended" mode for the 2024–2026 sweeps), plus the arXiv export API for metadata and verbatim abstracts. Full texts were read from arXiv PDFs where the verdict depends on them.
- No query contains the corpus author's name or any email.
- Corpus hits were excluded as prior art: arXiv:2602.00134 (Foundations I), arXiv:2610.03831 (*Jagged Competence*), the "Emergence Calculus" podcast and the author's own site. The same applies to any later paper that cites SBT, but none of the outside hits saved here mentions it. Full-text checks were made for Liu–Zhang 2026, Dehghani 2026 and Howe 2026.
- Each extract is saved as `sources/B2_<key>.txt`, with URL, access date, what was read, verbatim abstract or passages, and a preliminary verdict.

**What SBT states (the yardstick, from WHY.md §2 and Foundations I abstract, introduction and `rem:tk-interoperability`).**
1. **Packaging.** A layer is a lens q, a packaging E = U∘q that selects one representative per description, updates, and an audit. The layer's objects are the fixed points of an idempotent packaging. Order closures and the dynamics-induced E_{τ,f} are treated as one abstraction. Approximate objects are certified by a TV idempotence defect. Saturation (eⁿ = e) means strict growth needs a change of lens or packaging.
2. **Descent.** F descends through q when its domain is a union of fibres and no identified pair is sent to distinguished states (a *split pair*). For a total map, rF descends iff there is no split pair. There are two canonical repairs: the coarsest refinement of the source, ⟨q, rF⟩, and the finest coarsening of the target, R/≡_F (Foundations IV `thm:F2`).
3. **Three certificates.** Stability, novelty and directionality are three certificate families. They are stated as logically independent, with explicit non-implications. Directionality is path-space KL or cycle affinity, which coarse-graining by a time-homogeneous lens cannot increase (DPI). A protocol trap guards against hidden clocks.
4. **Strict extension.** A strict extension is witnessed by non-factorization of the new readout through the old one. Definable predicates are rare: 2^k of 2^N.
5. **Audit.** P6 is the audit role. Every result carries a stated grade, a receipt or a certificate, and some predictions are pre-registered, with failures reported.
6. **Lean.** A Lean 4 core is machine-checked, including all eight no-go theorems.

The corpus already credits the classical ingredients in Foundations I §2: closure operators and reflective subcategories, lumpability (Kemeny–Snell), DPI for path KL, Schnakenberg cycles and stochastic pumps. B1 covers those. B2 asks whether anyone has put them together as SBT does, or has stated SBT's specific notions.

---

## Capability 1: closure / idempotent packaging as the definition of emergent levels

### Queries (verbatim)
1. `closure operator definition of emergent level macro-level idempotent`
2. `emergence as fixed points of idempotent coarse-graining operator theory of levels`
3. `"closure operator" emergence hierarchy levels of organization complex systems`
4. `idempotent monad reflective subcategory emergence macro description coarse graining`
5. `arXiv 2025 emergent level "closure" coarse-graining fixed points "projection" macrostate idempotent` (extended)
6. `informational closure Markov lumpability level identification coarse-graining comparison Pfante Bertschinger Olbrich Jost`
7. `category theory emergence colimit hierarchy levels formal framework 2024`
8. `"Symmetries at the origin of hierarchical emergence"`
9. `"emergent level" defined as fixed point of completion or closure operator on descriptions philosophy of science`
10. `Elie Adam mathematical structure cascade effects emergent phenomena closure operators idempotent system maps`
11. `2026 arXiv emergence framework idempotent closure coarse-graining lens macro objects fixed points new paper` (extended)
12. `"Generalized Emergence through Coarse-Graining" category-theoretic framework functors`
13. `Jansma Hoel "Engineering emergence" coarse-graining design macroscale causal emergence 2.0`
14. `contextual emergence stability conditions generating partition Markov partition mental states Atmanspacher beim Graben`
15. `"approximate idempotence" OR "idempotence defect" coarse-graining Markov metastable states emergent objects timescale`
16. `Karoubi envelope split idempotent retraction "levels of description" emergence objects as retracts`

### Hits considered

| Reference | URL | Year | Verdict on capability 1 |
|---|---|---|---|
| Adam & Dahleh, *On the Mathematical Structure of Cascade Effects and Emergent Phenomena* (`B2_adam_dahleh_2019`) | https://arxiv.org/abs/1911.10376 | 2019 (thesis 2017) | **Partly states it, earlier.** Systems *are* closure operators: extensive, monotone and idempotent (A.1–A.3). The observable level ("phenome") is the fixed-point set of an idempotent kernel operator. Emergence ("generative effects") is a veil failing to preserve joins. **Missing:** lens-plus-section packaging; dynamical layers; an idempotence defect; saturation as the reason growth needs a new operator. |
| Adam, Dahleh & Ozdaglar, *Towards an Algebra for Cascade Effects* (`B2_adam_dahleh_ozdaglar_2017`) | https://arxiv.org/abs/1506.06394 | 2015–2017 | Related: systems characterised by fixed points of closure-type maps, in a theory of cascades. Background to the row above. |
| Rosas et al., *Software in the natural world* (`B2_rosas_etal_2024_software`) | https://arxiv.org/abs/2402.09090 | 2024 | **Related but different.** A level is a coarse-graining that is informationally, causally or computationally closed, organised as a lattice of lumpable coarse-grainings. There is no idempotent packaging and no fixed-point objects. B1 already lists this paper. |
| Rosas, *Symmetries at the origin of hierarchical emergence* (`B2_rosas_2025_symmetries`) | https://arxiv.org/abs/2512.00984 | Nov 2025 | **Related but different.** Equivariant dynamics give a hierarchy of informationally closed levels, indexed by subgroups. |
| Liu & Zhang, *Generalized Emergence through Coarse-Graining: A Category-Theoretic Framework* (`B2_liu_zhang_2026`) | https://arxiv.org/abs/2611.29302 | Nov 2026 (later) | **Related but different.** Descriptions are categories and coarse-grainings are functors. Emergence is attribute improvement along an admissible functor. There is no idempotent or fixed-point notion of a level. |
| Atmanspacher & beim Graben, *Contextual emergence of mental states* (`B2_atmanspacher_beimgraben_2005`) | https://arxiv.org/abs/q-bio/0512034 | 2005 | **Related.** Stability criteria select the macro partition (generating or Markov partitions). Stability selects the level, but not as fixed points of a packaging. |
| Barnett & Seth, *Dynamical independence* (`B2_barnett_seth_2021`) | https://arxiv.org/abs/2106.06511 | 2021 | **Related but different.** Information-theoretic closure: zero micro→macro transfer entropy. |
| Hoel, *Causal Emergence 2.0* (`B2_hoel_2025_ce2`); Jansma & Hoel, *Engineering Emergence* (`B2_jansma_hoel_2025`) | https://arxiv.org/abs/2503.13395 ; https://arxiv.org/abs/2510.02649 | 2025 | **Related but different.** Scales are coarse-grainings scored by causal measures. *Engineering Emergence* makes a design claim, but its notion of level is not closure. |
| La Guardia & Miranda (`B2_laguardia_miranda_2018`); Li et al. (`B2_li_etal_2023`) | https://arxiv.org/abs/1810.11697 ; https://arxiv.org/abs/2311.17403 | 2018; 2023 | **Related.** Categorical and homological emergence: underlying functors, and failure of exactness or colimit preservation. |
| Sticker, *The Architecture of Inter-Level Representation* (`B2_sticker_2026`) | https://arxiv.org/abs/2603.09626 | Mar 2026 (later) | **Related but different.** A philosophical "bridge theory" built from Partition, Magnitude and a "Closure" that selects states in the fibre. There is no operator. |
| Crutchfield, *The Calculi of Emergence* (`B2_crutchfield_1994`) | https://csc.ucdavis.edu/~cmg/compmech/pubs/CalcEmergTitlePage.htm | 1994 | **Related.** Levels come from causal-state equivalence and the innovation of new model classes (see capability 4). The title overlaps with "emergence calculus". |
| Background: Jagers op Akkerhuis "dual closure" (operator hierarchy); Bertschinger/Pfante informational closure; nLab idempotent monad = reflective subcategory; Karoubi envelope (idempotent splitting) | search snippets only | various | Classical or loosely related. Not saved: the first two are B1 territory, and the category-theory facts are textbook material the corpus already credits (MacLane, Borceux). |

---

## Capability 2: split-pair / fibre-constancy descent criteria (including partial maps)

### Queries (verbatim)
1. `lumpability condition kernel compatible partition coarse-grained dynamics descends quotient map "partial map"`
2. `dynamics descends to quotient iff map respects equivalence relation kernel congruence coarse-graining emergence criterion`
3. `coarsest refinement partition making dynamics lumpable algorithm "coarsest" bisimulation lumping finite Markov chain`
4. `"observational commutativity" coarse-graining macro dynamics commute with projection Görnerup Jacobi`
5. `2025 arXiv coarse-graining consistency condition "commuting diagram" macro dynamics exists iff fibres partition "abstraction" causal abstraction exact transformation` (extended)
6. `Hartmanis Stearns partition pair "m(π)" "M(τ)" operators sequential machines substitution property`
7. `partial map descends to quotient domain saturated union of equivalence classes partial function compatible with equivalence relation`
8. `Rosas Geiger Luppi Seth Jensen Mediano "Software in the natural world" computational closure causal closure lumpability`
9. `"coarse-graining" dynamical system "exact" macro dynamics "conjugacy" OR "semiconjugacy" fibres "emergent dynamics" criterion necessary sufficient 2024`
10. `"partition pair" "smallest partition" "largest partition" m operator M operator Hartmanis Stearns Mm-pair`
11. `Barnett Seth dynamical independence emergent macroscopic variables "dynamical independence" coarse-graining criterion`

### Hits considered

| Reference | URL | Year | Verdict on capability 2 |
|---|---|---|---|
| Hartmanis & Stearns, *Algebraic Structure Theory of Sequential Machines* (`B2_hartmanis_stearns_1966`; read via secondary teaching pages) | https://pld.ttu.ee/decomposition/theory/partition_pair.html ; https://www.cs.columbia.edu/~unger/cs6831/04f/structNotes.htm | 1960–1966 | **States the core of it (total maps), much earlier.** A partition pair (π, π′) requires that states in one π-block go to one π′-block under each input. That is "no split pair". S–O pairs are descent of an output readout. Closed partitions are the S.P. partitions. The m and M operators give the least and greatest partner partitions. Together these are the content of SBT's two canonical repairs, specialised to one map. **Missing:** partial maps with fibre-saturated domains; the "split pair" name. **Check:** the m/M wording must be verified at the 1966 primary source. |
| Butterfield, *Laws, causation and dynamics at different levels* (`B2_butterfield_2012_levels`) | https://pmc.ncbi.nlm.nih.gov/articles/PMC3262312/ | 2011–2012 | **Partly states it, earlier.** If every macro-cell's image under T lies in one macro-cell, T induces deterministic macro-dynamics ("meshing"). Ellis calls this the "principle of equivalence of classes". There are no repairs and no partial-map clause. |
| Carroll & Parola, *What Emergence Can Possibly Mean* (`B2_carroll_parola_2024`) | https://arxiv.org/abs/2410.15468 | Oct 2024 | **Partly states it, earlier.** Type-0 emergence is a many-to-one map that commutes with time evolution, on a restricted domain of applicability A_E, which makes it a partial map. Exactness may be only approximate. The domain is *not* required to be a union of fibres. There is no split-pair test and no repairs. |
| Dehghani, *Autonomous Physical Computation: A Categorical Closure Criterion* (`B2_dehghani_2026`) | https://arxiv.org/abs/2607.23902 | Jul 2026 (later) | **Partly states it, later.** It proves that F descends to X/∼Π iff Π(x)=Π(x′) ⇒ Π(Fx)=Π(Fx′) on a domain U. The failure mode ("aliasing") is SBT's split pair, unnamed. U is not required to be fibre-saturated, and there are no canonical repairs. It does not cite SBT. It is independent evidence that the criterion itself is folklore. |
| Liu & Zhang 2026 (`B2_liu_zhang_2026`) | https://arxiv.org/abs/2611.29302 | Nov 2026 (later) | **Partly states it, later.** The strict-closure square Φ(Kx) = K_M Φ(x) is stated as "a standard form of lumpability (dynamical factorization)", with a sup-distance "closure defect" for approximate closure. There is no fibre or split-pair form and no repairs. |
| Rosas et al. 2024 (`B2_rosas_etal_2024_software`) | https://arxiv.org/abs/2402.09090 | 2024 | **Partly states it, earlier.** Computational closure is a commuting condition for automaton transitions through a pair of coarse-grainings. Strong and weak lumpability characterise it. |
| Duarte, Amaral, Terra Cunha & Leifer (`B2_duarte_etal_2020`); Kabernik (`B2_kabernik_2018`) | https://arxiv.org/abs/2011.10349 ; https://arxiv.org/abs/1801.09770 | 2020; 2018 | **Related.** Necessary and sufficient conditions for effective quantum or stochastic dynamics to exist under coarse-graining (descent in a linear or CPTP setting). |
| Rubenstein et al., *Causal Consistency of SEMs* (`B2_rubenstein_etal_2017`); Lorenz & Tull, *Causal and Compositional Abstraction* (`B2_lorenz_tull_2026`) | https://arxiv.org/abs/1707.00819 ; https://arxiv.org/abs/2602.16612 | 2017; Feb 2026 | **Related.** Exact transformations and natural-transformation abstractions: commuting conditions on interventions or queries, not on state dynamics. |
| Michel & Siegle, *Formal Error Bounds for the State Space Reduction of Markov Chains* (`B2_michel_siegle_2024`) | https://arxiv.org/abs/2403.07618 | 2024 | **Related.** Error bounds for lumped chains. It notes that exact and ordinary lumpability are stricter than needed for zero error. |
| Background (snippets only, not saved): Kemeny–Snell lumpability; Paige–Tarjan partition refinement; LUMP / Derisavi–Hermanns–Sanders "optimal (coarsest) lumping"; Wimmer et al. fixpoint lumping; Haag & Tamusiunas 2026 (partial actions: invariant equivalence relations induce partial functions on the quotient, arXiv:2609.25346) | — | classical; 2026 | **Known.** The *iterated* coarsest stable refinement (bisimulation or lumping quotient) is classical. SBT's one-step source repair ⟨q, rF⟩ is its first step. The corpus already credits Kemeny–Snell. |

**Not reached at primary source (carry to B2b):** Görnerup & Jacobi's "observational commutativity" (2010), Pfante et al. 2014 (closure measures for the tent map), Wolpert, Grochow, Libby & DeDeo 2014, Egri-Nagy *Algebraic Emergence* (quotient semigroups; PhilArchive returned 403), and the Hartmanis–Stearns book itself.

---

## Capability 3: typed separation of stability, novelty and directionality

### Queries (verbatim)
1. `emergence criteria stability novelty irreversibility independent separate certificates framework`
2. `coarse-graining cannot create arrow of time entropy production data processing inequality path KL coarse-grained lower bound`
3. `"open-endedness" requires changing the rules not iterating formal definition novelty emergence strict extension`
4. `taxonomy of emergence notions conflated distinguish robustness novelty irreversibility logically independent 2025` (extended)
5. `emergence robustness versus novelty versus time asymmetry distinct criteria levels "autonomy" "novelty" Crowther dependence novelty autonomy emergence spacetime`
6. `hidden time-dependent protocol apparent irreversibility coarse-grained observation spurious arrow of time stochastic pump hidden driving detection`
7. `"objecthood" "irreversibility" "novelty" emergence three distinct notions not implying each other coarse-grained dynamics`

### Hits considered

| Reference | URL | Year | Verdict on capability 3 |
|---|---|---|---|
| Butterfield, *Emergence, Reduction and Supervenience: a Varied Landscape* (`B2_butterfield_2011_landscape`) | https://arxiv.org/abs/1106.0704 | 2011 | **Partly, earlier.** Emergence is novelty plus robustness, argued logically independent of reduction and of supervenience. It separates inter-level notions, but has no directionality and no certificates. |
| Gomez-Marin, Parrondo & Van den Broeck, *Lower bounds on dissipation upon coarse graining* (`B2_gomezmarin_parrondo_vdb_2008`) | https://arxiv.org/abs/0807.1027 | 2008 | **States the directionality component, earlier.** Coarse-grained KL bounds dissipation from below (DPI). This is a known ingredient that the corpus credits. It does not separate the three certificates. |
| Esposito & Parrondo, *Stochastic thermodynamics of hidden pumps* (`B2_esposito_parrondo_2013`) | https://arxiv.org/abs/1310.2987 | 2013 | **Related, earlier.** A hidden time-dependent pumping mechanism makes the coarse-grained entropy production exceed the actual one: an apparent arrow from a hidden protocol. This is the physics behind SBT's time-dependent-observation caveat and its protocol trap. |
| Liu & Zhang 2026 (`B2_liu_zhang_2026`) | https://arxiv.org/abs/2611.29302 | Nov 2026 (later) | **Partly, later.** Two typed criteria: structural admissibility (closure) is kept separate from attribute improvement. Closure defects "are not attributes that independently witness emergence". There is no stability/novelty/directionality triple. |
| Carroll & Parola 2024 (`B2_carroll_parola_2024`) | https://arxiv.org/abs/2410.15468 | 2024 | **Related.** Replaces "novelty" and "surprise" with state and dynamics criteria. No typed separation. |
| McKenzie, *Emergence: from physics to biology…* (`B2_mckenzie_2025`) | https://arxiv.org/abs/2508.08548 | 2025 | **Related.** Novelty is defining. Other characteristics are not shown necessary or sufficient for it. A catalogue, not certificates. |
| Hughes et al., *Open-Endedness is Essential for ASI* (`B2_hughes_etal_2024`) | https://arxiv.org/abs/2406.04268 | 2024 | **Related.** Open-endedness is novelty plus learnability relative to an observer. |
| Snippets only, not saved: Yu, Leighton & Lynn, *Coarse-graining dynamics to maximize irreversibility* (arXiv:2506.01909, 2025); Crowther, dependence/novelty/autonomy (Synthese 2026, paywalled; arXiv:1912.12065) | — | 2019–2026 | **Related.** Irreversibility under coarse-graining (consistent with DPI). A dependence/novelty/autonomy split in spacetime emergence. Neither separates the three certificates. |

---

## Capability 4: strict theory extension as non-factorization

### Queries (verbatim)
1. `emergent property defined as observable not measurable with respect to lower-level sigma-algebra non-definable predicate emergence`
2. `emergence as non-definability model theory "Beth definability" emergent predicate not definable from base vocabulary`
3. `theory extension conservative vs non-conservative emergence new level "does not factor through" observable readout coarse-graining`
4. `Nagel reduction bridge laws emergence failure of definability Butterfield "emergence, reduction and supervenience" novel robust behaviour definitional extension`
5. `2025 2026 arXiv "strict extension" emergence theory new observable "not definable" lower level formal` (extended)
6. `Baas hyperstructures observational emergence "Obs" property emergent if observable at higher level not lower`
7. `Cariani emergence relative to a model new observables measuring devices creative emergence`
8. `Doob-Dynkin factorization lemma emergence macro observable "measurable with respect to" coarse-grained sigma-algebra novelty new variable`

### Hits considered

| Reference | URL | Year | Verdict on capability 4 |
|---|---|---|---|
| Cariani, emergence-relative-to-a-model and creative emergence, as summarised by Bonabeau & Dessalles (`B2_cariani_bonabeau_dessalles`) | https://intellectica.org/SiteArchives/archives/n25/Cariani_Resume.htm ; https://arxiv.org/abs/1108.4279 | 1989–1997 | **Partly states it, earlier.** Novelty is the need for a *new observable* that the model's existing observables cannot supply ("semantic" or creative emergence), detected as a rise in effective dimension. **Missing:** non-factorization as a formal witness; the counting lemma. |
| Baas, *Emergence, hierarchies, and hyperstructures* (`B2_baas_1994`; secondary only) | https://www.santafe.edu/research/results/working-papers/on-emergence-and-explanation | 1994 | **Related to partly.** Observational emergence: P ∈ Obs₂(S₂) and P ∉ Obs₂(S₁ᵢ), i.e. observable at the new level and not at the old. It is not stated as factorization through a fixed lens. The primary source has not been read. |
| Crutchfield, *The Calculi of Emergence* (`B2_crutchfield_1994`) | https://csc.ucdavis.edu/~cmg/compmech/pubs/CalcEmergTitlePage.htm | 1994 | **Partly states the anti-saturation idea, earlier.** A new level needs innovation of a new model class when the current one fails. Iterating within a class does not suffice. There is no non-factorization witness. |
| Butterfield 2011 (`B2_butterfield_2011_landscape`) | https://arxiv.org/abs/1106.0704 | 2011 | **Related.** Reduction as definitional extension (Nagel), and supervenience collapsing into definability via Beth's theorem. This is the logical background of "not definable from the old level". |
| Sticker 2026 (`B2_sticker_2026`); Hughes et al. 2024 (`B2_hughes_etal_2024`) | see above | 2024–2026 | **Related.** "Closing vs introducing rules" (Mirror Test). Novelty relative to an observer model. |
| Classical background (not saved): Doob–Dynkin lemma (g is σ(f)-measurable iff g = h∘f); Beth definability | Wikipedia | classical | **Known mathematics.** "Definable from the old level" ⇔ "factors through the old readout" is textbook. The 2^k-of-2^N count is elementary. What is new in SBT is using non-factorization as the *certificate* of strict extension, paired with the saturation theorem. |

---

## Capability 5: audit, receipt or certificate calculi for emergence claims

### Queries (verbatim)
1. `falsifiable test of emergence claims pre-registration certificate emergence measure audit`
2. `emergence claims in large language models evaluation protocol metric artifact "emergent abilities" mirage falsifiable criteria`
3. `operational test for emergence "emergence test" formal procedure deciding whether a macro level is emergent statistical test causal emergence significance`
4. `Crutchfield "The calculi of emergence" computation dynamics induction intrinsic emergence hierarchical machine reconstruction`
5. `"emergence" claims receipts proof-carrying certificates verifiable evidence ledger scientific claims machine-checkable 2025` (extended)
6. `emergence claim checklist reporting standard "what counts as evidence" for emergent level falsification protocol complex systems 2024 2025`

### Hits considered

| Reference | URL | Year | Verdict on capability 5 |
|---|---|---|---|
| Howe, *Capability Emergence Can Be Forecast… Blind Pre-Registered Gate* (`B2_howe_2026`) | https://arxiv.org/abs/2609.19000 | Jul 2026 (later) | **Partly, later.** Pre-registered blind gates, "certified false alarms" and a "kill ledger" of fired kill criteria, applied to claims about the timing of capability emergence in networks. It is domain-specific practice. It has no theory of what a level may certify. It does not cite SBT. |
| Rosas, Mediano et al., *Reconciling emergences* (`B2_rosas_mediano_2020`) | https://arxiv.org/abs/2004.08220 | 2020 | **Partly, earlier.** Practical, computable sufficient criteria (e.g. Ψ) for testing causal-emergence claims from data. These are tests, not a receipt calculus. |
| Schaeffer, Miranda & Koyejo, *Are Emergent Abilities of LLMs a Mirage?* (`B2_schaeffer_etal_2023`) | https://arxiv.org/abs/2304.15004 | 2023 | **Related.** A falsification protocol for one claim family: does the claimed emergence survive a change of metric? |
| Dehghani 2026 (`B2_dehghani_2026`) | https://arxiv.org/abs/2607.23902 | 2026 | **Related.** A criterion that separates memory from autonomous computation. Not an audit calculus. |
| Crutchfield 1994 (`B2_crutchfield_1994`) | see above | 1994 | **Related only by name** ("calculi"). Complexity metrics for detecting emergence. |
| Snippets only, not saved: ACME WATCH measurement protocol (Zenodo 18476056, Feb 2026: a "falsifiable, measurement-only protocol" for toy systems, no certification); generic claim and evidence ledgers (trust-ledger, evidence-ledger-mcp; arXiv:2607.26512, 2609.17631) | — | 2025–2026 | **Related but different.** General research-integrity tooling, or toy monitoring, not specific to emergence. |

---

## Capability 6: machine-checked theories of emergence, coarse-graining or lumpability

### Queries (verbatim)
1. `Lean 4 formalization lumpability Markov chain coarse-graining`
2. `machine-checked formalization of emergence Coq Isabelle Lean emergent behavior theory`
3. `Isabelle Coq formalization bisimulation probabilistic lumping quotient Markov chain verified`
4. `formalized in Lean entropy production stochastic thermodynamics data processing inequality KL divergence mathlib`
5. `2025 2026 arXiv Lean formalization "causal emergence" OR "renormalization group" OR "coarse graining" OR "abstraction" verified proof` (extended)
6. `Lean mathlib "ClosureOperator" formalization fixed points closed elements Galois connection`
7. `Coq verified Markov chain lumping state space reduction certified bisimulation minimization proof assistant`
8. `formal verification of causal abstraction interventional consistency proof assistant Lean Isabelle`
9. `Isabelle AFP Archive of Formal Proofs Markov chain lumpable quotient probabilistic bisimulation entry`
10. `Lean 4 formalization "emergence" theory 2026 machine-checked levels of description macro micro`

### Hits considered

| Reference | URL | Year | Verdict on capability 6 |
|---|---|---|---|
| Shroyer, *sgc* Lean 4 library (`B2_sgc_lean_2026`) | https://reservoir.lean-lang.org/@JasonShroyer/sgc | 2026 (later) | **Partly, later.** Claims machine-checked bounds on approximate-lumpability trajectory error and Dirichlet-gap results for finite Markov generators, with some results conditional on declared axioms. Its "emergence" is interpretive only. It is a self-described experimental hobby project. |
| Mathlib `Order.Closure` and quotient lifting (`B2_mathlib_closure_quotient`) | https://leanprover-community.github.io/mathlib_docs/order/closure | ongoing | **Related (infrastructure).** Closure operators with fixed points, and descent through quotients, are library facts. Nothing in it is about emergence. |
| Degenne, *Markov kernels in Mathlib's probability library* (`B2_degenne_2025`) | https://arxiv.org/abs/2510.04070 | 2025 | **Related (infrastructure).** Kernels, entropy and KL in Mathlib. |
| Hölzl & Nipkow, *Markov Models*, Isabelle AFP (`B2_holzl_afp_markov`) | https://www.isa-afp.org/browser_info/current/AFP/Markov_Models/outline.pdf | 2017–2025 | **Related.** Machine-checked Markov chains and MDPs with bisimulation. No theory of levels. |
| Snippets only, not saved: Causalean / CausalForge (Lean causal-inference library, arXiv:2607.22511), Lean graph-surgery/do-operator (arXiv:2608.17634), Coq causal models (MIT thesis 2025), Lean control theory (arXiv:2607.19727) | — | 2025–2026 | **Related but different.** Machine-checked causal or control theory, not emergence or coarse-graining. |

---

## Preliminary verdicts per capability (space searched as above)

| # | Capability | Preliminary verdict | Basis |
|---|---|---|---|
| 1 | Closure / idempotent packaging defines levels | **Partly known** | Idempotent closure and kernel operators with fixed-point "phenomes" as the observable level: Adam–Dahleh 2017/2019, earlier. Closed coarse-grainings as levels: Rosas et al. 2024; Rosas 2025. **Not found:** a layer as lens + section packaging E = U∘q whose fixed points are its objects, uniform over order closures and dynamics-induced E_{τ,f}, with a TV idempotence defect and saturation forcing a change of operator. |
| 2 | Split-pair / fibre-constancy descent | **Known (core); partly known (repairs); not found (partial-map clause)** | The criterion is classical and restated often: Hartmanis–Stearns 1966 partition pairs; Kemeny–Snell; Butterfield 2012; Carroll–Parola 2024; Dehghani 2026; Liu–Zhang 2026. The two canonical repairs correspond to Hartmanis–Stearns m/M (pair algebra) and to coarsest-lumping refinement (to be verified at the primary source). **Not found:** "the domain must be a union of fibres" for partial maps (Carroll–Parola and Dehghani use restricted domains without it), or the "split pair" name. This agrees with the corpus's own description of F2 as elementary. |
| 3 | Typed separation of stability, novelty, directionality | **Not found** as a stated triple with non-implications | The components are known: DPI for path KL (Gomez-Marin et al. 2008 and the corpus's credited line); hidden-protocol apparent arrows (Esposito–Parrondo 2013); independence of novelty+robustness from reduction (Butterfield 2011); admissibility kept separate from attribute (Liu–Zhang 2026, later). |
| 4 | Strict extension as non-factorization | **Partly known** | Definability ⇔ factorization is textbook (Doob–Dynkin, Beth). Novelty as the need for new observables or a new model class: Cariani 1989–97, Baas 1994, Crutchfield 1994. **Not found:** non-factorization of the readout used as the *certificate* of strict extension, paired with saturation and the rarity count. |
| 5 | Audit / receipt calculus for emergence claims | **Not found** as a general calculus; **partly known** as practice | Data tests: Rosas et al. 2020. Metric-change falsification: Schaeffer et al. 2023. Pre-registered gates and kill ledgers for emergence forecasts: Howe 2026, later and domain-specific. |
| 6 | Machine-checked theory of emergence / coarse-graining | **Not found** for emergence; **partly known** for coarse-graining infrastructure | Mathlib closure operators and KL; Isabelle Markov models; Lean *sgc* approximate lumpability (2026, later, partly axiomatic). |

**No earlier work found states SBT's combination:** packaging-defined layers, descent with a partial-map clause and canonical repairs, three independent certificate families, a non-factorization novelty witness, audit grading, and a Lean core. Two items should be presented as known, not new:
- the fibre-constancy descent criterion with its canonical repairs (Hartmanis–Stearns; Kemeny–Snell; Butterfield);
- the closure-operator / fixed-point reading of an observable level (Adam–Dahleh).

Both are earlier than January 2026, and the overview's "known / new" wording should credit them. None of the 2026 neighbours (Liu–Zhang, Dehghani, Sticker, Howe, Lorenz–Tull, *sgc*) cites SBT. None of them states an SBT notion beyond the folklore descent criterion.

## Nearest neighbours to carry into B2b

1. **Adam & Dahleh 2019** (with Adam's 2017 thesis). Closure operators as systems, fixed-point phenomes, emergence as join non-preservation. This is the closest order-theoretic neighbour for capability 1.
2. **Hartmanis & Stearns 1966**. Partition pairs, m/M operators and pair algebra: the earlier home of descent plus repairs. Read the primary source.
3. **Liu & Zhang 2026**. Category-theoretic coarse-graining with strict and approximate closure and a closure defect; admissibility is kept separate from attribute. It is the closest 2026 work. B1 already names Liu & Zhang.
4. **Rosas et al. 2024 + Rosas 2025**. Closure-based hierarchical levels and lumpability. Already planned.
5. **Carroll & Parola 2024**. Emergence as a commuting map on a restricted (partial) domain.
6. **Crutchfield 1994 / Shalizi–Crutchfield**. Calculi of emergence; new model class as a new level. Already planned.
7. **Cariani (ERM) and Baas 1994**. Novelty as a new observable. Read the primaries.
8. **Butterfield 2011, 2012**. Novelty+robustness independence; the meshing criterion.
9. **Dehghani 2026**. Descent iff fibre preservation (folklore check). **Howe 2026**. Pre-registered audit discipline for emergence claims.
10. **Barnett–Seth 2021; Hoel 2025; Jansma–Hoel 2025**. Already planned or adjacent, for the "what is a level" row.

**Gaps to close in B2b or B3:**
- Görnerup–Jacobi 2010 and Pfante et al. 2014 (observational commutativity and closure measures).
- Wolpert et al. 2014.
- Derisavi–Hermanns–Sanders 2003.
- Egri-Nagy, *Algebraic Emergence*.
- Crowther (Synthese 2026).
- Primary texts of Hartmanis–Stearns, Cariani and Baas.

The search used one web engine plus the arXiv API, with no citation-graph chaining. B3's blind search should therefore try Semantic Scholar or Google Scholar citation chains from Adam–Dahleh and Hartmanis–Stearns.
