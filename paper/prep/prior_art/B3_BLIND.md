# B3 blind adversarial prior-art search

Search date: 2026-11-28. Method: web search plus primary-source reads (arXiv abstract and HTML pages, one full-text PDF extraction). No local project files were read. Verification levels are marked per entry:
- **[V-full]**: statement read in the primary text.
- **[V-abs]**: abstract or publisher page read.
- **[V-sec]**: known from secondary sources or background knowledge, not re-read this session.

Capabilities searched:
1. Emergent level = fixed points of an idempotent closure/completion applied to a coarse-graining (lens, then choice of representative).
2. Descent criterion: an update descends iff no fibre is split (fibre-constancy), with explicit repairs (refine source / coarsen target), including partial maps.
3. Stability, novelty and directionality as three logically independent properties with separate certificates and countermodels.
4. Strict novelty as non-factorization through the old description.
5. Audit/certificate calculus: pass/fail certificates, pre-registered predictions, defects that are zero exactly when the test passes.
6. Machine-checked formalization (Lean/Coq/Isabelle/Agda) of emergence, coarse-graining, lumpability or closure for dynamical/stochastic systems.
7. A combined framework with a small fixed number of closure roles.

---

## 0. Self-hits (the framework under study, not prior art)

Searches for capabilities 1, 3, 6 and 7 repeatedly returned the framework's own preprints. They are listed so that no reader mistakes them for independent prior art.

- "Six Birds: Foundations of Emergence Calculus", arXiv:2602.00134 (2026); Zenodo record 18365949. https://arxiv.org/abs/2602.00134 [V-abs]. Search-engine summaries state that it treats "order-theoretic closure operators and dynamics-induced endomaps E_(τ,f) (built from a Markov kernel, a coarse-graining lens, and a timescale) ... uniformly via the abstraction of idempotent endomaps and their fixed points", and that it treats stability, novelty and irreversibility as having distinct certificates. The project also reports a small Lean core.
- "Six Birds: No-Go Theorems for Audited Emergence", Zenodo 23343446 (2026). https://zenodo.org/records/23343446 [V-abs]. Reports Lean 4/Mathlib machine-checked theorems.

No independent work found below cites or reproduces this combination.

---

## 1. Ranked hits

### Rank 1. Abstract interpretation: closure-operator abstraction and completeness, with minimal refinement and simplification
This line of work is the strongest external match for capabilities 1 and 2. It is formally very close, but it is not framed as a theory of emergence or of physical levels.

**1a. Cousot, P. & Cousot, R. (1979).** "Systematic design of program analysis frameworks." POPL '79, 269–282. https://doi.org/10.1145/567752.567778 [V-sec; restated verbatim in 1b]
- Capability 1 (strong, formal analog): abstract domains are upper closure operators on the concrete lattice. A Galois insertion (α, γ) gives ρ = γ∘α, which is a lens (α) followed by a choice of canonical representative (γ). The abstract level is the fixed-point set of ρ.

**1b. Giacobazzi, R., Ranzato, F. & Scozzari, F. (1998).** "Complete abstract interpretations made constructive." MFCS '98, LNCS 1450, 366–377. https://www.math.unipd.it/~ranzato/papers/mfcs98.pdf [V-full, text extracted]
- Capability 1, quote: "an abstract domain is specified as an (upper) closure operator ... i.e., a monotone, idempotent and extensive operator on C ... each ρ ∈ uco(C) is uniquely determined by the set of its fixpoints, which is its image, i.e. ρ(C) = {x ∈ C | ρ(x) = x}".
- Capability 2, quote: Definition 3.1, "the pair ⟨ρ, η⟩ is complete for f if η ∘ f = η ∘ f ∘ ρ". Here the input abstraction ρ and the output abstraction η are separate, which matches a source/target split. Prop. 3.2(iv): "If ⟨ρ, η⟩ ∈ Γ(C, D, F), δ ⊑ ρ and β ⊒ η, then ⟨δ, β⟩ ∈ Γ(C, D, F)". In words, refining the source or coarsening the target preserves completeness.
- Repairs: Definition 3.3 gives the "complete kernel of η relative to ρ" (the most concrete coarsening of the target) and the "least complete extension of ρ relative to η" (the most abstract refinement of the source). Quote: "the complete kernel of B relative to A [is] the greatest domain contained in both B and L_f(A)", and "the least complete extension of A relative to B [is] the least domain which contains both A and R_f(B)". The two operators form an adjunction. Kernels "always exist". Extensions exist for continuous f.
- Coverage: capability 2 is covered almost completely at the lattice level, including both named repairs. Partial maps are covered implicitly, because monotone functions on powersets include the image and preimage of partial maps, but the papers do not spell this out. The papers do not state the "no fibre split" wording; it appears in partition form in 1d.

**1c. Giacobazzi, R., Ranzato, F. & Scozzari, F. (2000).** "Making abstract interpretations complete." J. ACM 47(2), 361–416. https://doi.org/10.1145/333979.333989 [V-abs/V-sec]
- Journal version of 1b. It introduces the "complete shell" (the most abstract refinement that makes the abstraction complete) and the "complete core" (the most concrete simplification that does). Capability 2 repairs: strong.

**1d. Ranzato, F. & Tapparo, F.** "Strong preservation as completeness in abstract interpretation" (ESOP 2004, LNCS 2986, 18–32); "Generalized strong preservation by abstract interpretation" (arXiv:cs/0401016; J. Logic and Computation, 2007); "Generalizing the Paige–Tarjan algorithm by abstract interpretation" (arXiv:cs/0612120; Information and Computation 206, 2008). https://arxiv.org/abs/cs/0612120 [V-full, partial read]
- Capability 2 in partition (fibre) form. Quote: a partition "is PT stable when for any block" B and every block B′, either B ⊆ pre(B′) or B ∩ pre(B′) = ∅. This is the no-split condition. The repair is PTsplit, "replacing each block" B with B ∩ pre(S) and B \ pre(S), and it computes "the coarsest refinement of a state partition which is a bisimulation". In closure form: forward completeness is f∘μ = μ∘f∘μ, backward completeness is μ∘f = μ∘f∘μ, and the "forward complete shell" is the most abstract forward-complete refinement. Bisimulation, simulation and stuttering are recast as completeness properties, and the minimal refinement is "a greatest fixed point".
- Coverage: capability 2 is strong (criterion, refine-source repair, existence and algorithm). Capability 1 is strong as formalism.

**1e. Giacobazzi, R. & Ranzato, F. (2010).** "Example-guided abstraction simplification." ICALP 2010, LNCS 6199, 211–222. https://doi.org/10.1007/978-3-642-14162-1_18 [V-abs]
- Capability 2, coarsen repair: the explicit dual of CEGAR refinement. It removes "abstract values ... in a maximal way while retaining exactly the same approximate behavior". It can be combined with CEGAR.
- Capability 5 (weak): CEGAR-style spurious counterexamples act as pass/fail witnesses for an abstraction. See Clarke, Grumberg, Jha, Lu & Veith, "Counterexample-guided abstraction refinement", CAV 2000 / J. ACM 50(5) 2003 [V-sec].

**What this line lacks:** any notion of emergence or novelty (4), arrow of time (3), pre-registration (5), or stochastic dynamics. Capability 6 is covered only by generic mechanizations of Galois connections (see Rank 9).

### Rank 2. Rosas, F. E., Geiger, B. C., Luppi, A. I., Seth, A. K., Polani, D., Gastpar, M. & Mediano, P. A. M. (2024). "Software in the natural world: A computational approach to hierarchical emergence." arXiv:2402.09090 (v1 title: "...emergence in complex multi-level systems"). https://arxiv.org/abs/2402.09090 [V-abs + HTML partial]
- Capability 1 (partial): emergent levels are coarse-grainings that are informationally, causally or computationally closed. Quote: "the collection of all causally closed coarse-grainings can be shown to be hierarchically organised as a lattice". Levels are selected by a closure *property*, not by the fixed points of an idempotent operator.
- Capability 2 (partial, stochastic): quote: "a microscopic process has causally/informationally closed levels if and only if its causal states are strongly lumpable". Computational closure means the ε-machine of the macro is a coarse-graining of the micro ε-machine. That is a factorization condition on automata. There are no explicit repair operators.
- Capability 5 (partial): informational closure is defined by a conditional mutual information that vanishes exactly when the macro needs no micro information. This is a zero-iff defect. There is no certificate calculus or pre-registration.
- Capability 4 (weak): levels "can be thoroughly described without relying on the full microscopic theory". There is no non-factorization criterion for novelty.
- Capabilities 3 and 6: none (no arrow of time; not mechanized).

### Rank 3. Baez, J. C. & Courser, K. (2018). "Coarse-graining open Markov processes." Theory and Applications of Categories 33, 1223–1268. arXiv:1710.11343. https://arxiv.org/abs/1710.11343 [V-abs; section detail via the follow-up arXiv:2008.02394]
- Capability 1 (partial, structural): a coarse-graining is a map p: X → X′ together with a stochastic section s with p s = 1. This is literally a lens followed by a choice of representative, and s∘p is an idempotent. The induced generator is H′ = p H s. Quote from the follow-up: "Let p: X → X′ be a function between finite sets with a stochastic section s ... Then H′ = p_* H s is also infinitesimal stochastic". The paper does not define levels as fixed points of s∘p.
- Capability 2 (partial): the lumpable case, in which the coarse-graining commutes with the dynamics (p H = H′ p), is singled out ("the lumpable case is better behaved"). Non-surjective p are allowed. There are no repair operators.
- Category theory: a symmetric monoidal double category whose 2-morphisms are coarse-grainings, with compatibility with black-boxing.

### Rank 4. Pfante, O., Bertschinger, N., Olbrich, E., Ay, N. & Jost, J. (2014). "Comparison between different methods of level identification." Advances in Complex Systems 17(2), 1450007. https://doi.org/10.1142/S0219525914500076 [V-abs]. Also Bertschinger, Olbrich, Ay & Jost (2006), "Information and closure in systems theory", in *Explorations in the Complexity of Possible Life* (IOS Press) [V-sec].
- Capability 1 (partial): quote: "Levels of a complex system are characterized by the fact that they admit a closed functional description". Levels are connected by coarse-graining.
- Capability 2 (partial): the paper compares informational closure, observational commutativity, the existence of a commuting transition kernel, and Markovianity or lumpability of the upper process, and shows implications between them. A secondary report states that informational closure implies lumpability. arXiv:2402.09090 later reports counterexamples for higher-order lumpability.
- Capability 5 (partial): closure is measured by I(Y_{t+1}; X_t | Y_t), which is zero iff the level is informationally closed. This is a zero-iff defect, but no audit protocol is given.

### Rank 5. Classical lumpability and bisimulation-minimisation (capability 2, stochastic and transition systems)
- **Kemeny, J. G. & Snell, J. L. (1960).** *Finite Markov Chains*, Van Nostrand, Thm 6.3.2 [V-sec]. A chain is lumpable w.r.t. a partition iff for every pair of blocks the probability of moving into the target block is constant across the source block. This is fibre-constancy of the pushed-forward kernel. No repair.
- **Paige, R. & Tarjan, R. E. (1987).** "Three partition refinement algorithms." SIAM J. Comput. 16(6), 973–989 [V-sec]. Coarsest stable refinement, i.e. the refine-source repair.
- **Derisavi, S., Hermanns, H. & Sanders, W. H. (2003).** "Optimal state-space lumping in Markov chains." Information Processing Letters 87(6), 309–315. https://research.utwente.nl/en/publications/optimal-state-space-lumping-in-markov-chains/ [V-abs]. Computes the coarsest lumpable refinement (optimal lumping quotient) in O(m log n). Refine-source repair for Markov chains.
- **Buchholz, P. (1994).** "Exact and ordinary lumpability in finite Markov chains." J. Appl. Probab. 31(1), 59–75 [V-sec]. Separates forward (ordinary) from backward (exact) lumpability.
- Coverage: capability 2 is strong for the criterion and refine-source. None of these gives a coarsen-target repair or treats partial maps.

### Rank 6. Israeli, N. & Goldenfeld, N. (2006). "Coarse-graining of cellular automata, emergence, and the predictability of complex systems." Phys. Rev. E 73, 026203. arXiv:nlin/0508033. https://arxiv.org/abs/nlin/0508033 [V-abs + secondary quote]
- Capability 2 (partial): emergence is a coarse-grained CA B with projection P satisfying P·f_A^T = f_B·P exactly ("In order for B and P to provide a coarse-grained emulation of A they must satisfy the commutativity condition"). The search is brute force. There are no repair operators, but the time-scale parameter T acts as an extra degree of freedom.
- Capability 4 (weak): irreducible CAs (such as rule 110) become predictable at the coarse level.

### Rank 7. Butterfield, J. (2011). "Emergence, reduction and supervenience: a varied landscape." Found. Phys. 41(6), 920–960. arXiv:1106.0704. https://arxiv.org/abs/1106.0704 [V-abs]
- Capability 4 (partial, philosophical-logical): "I shall take emergence as behaviour that is novel and robust relative to some comparison class". Reduction is deduction with auxiliary definitions (definitional extension), and supervenience allows "infinitely long definitions". Beth's definability theorem is used. This is the closest published statement of novelty as non-definability.
- Capability 3 (partial analog): the paper argues that emergence is logically independent of reduction and of supervenience, with examples for each combination. This is independence between *different* properties (novelty, reduction, supervenience), not stability, novelty and directionality.

### Rank 8. Arrow of time versus coarse-graining (capability 3, partial: directionality not tied to closure)
- **Gorban, A. N. (2006).** "Basic types of coarse-graining." In *Model Reduction and Coarse-Graining Approaches for Multiscale Phenomena* (Springer), 117–176. arXiv:cond-mat/0602024. https://arxiv.org/abs/cond-mat/0602024 [V-abs]. Ehrenfests' coarse-graining alternates exact motion with projection onto a quasi-equilibrium (MaxEnt) representative, which is a lens plus representative. It comes with "the theorem about entropy overproduction". Capability 1 is weak (the projection is idempotent but levels are not defined as its fixed points). Capability 3 is partial (directionality is produced by the coarse-graining step).
- **Puglisi, A., Pigolotti, S., Rondoni, L. & Vulpiani, A. (2010).** "Entropy production and coarse graining in Markov processes." J. Stat. Mech. P05015. arXiv:1002.4520 [V-abs]. Decimating fast states can make mean entropy production vanish, while the fluctuation relation survives even when Markovianity is lost. These are countermodel-style separations of directionality from coarse-grained Markovianity.
- **Esposito, M. (2012).** "Stochastic thermodynamics under coarse graining." Phys. Rev. E 85, 041125. arXiv:1112.5410 [V-abs]. **Strasberg & Esposito (2017)**, arXiv:1703.05098: coarse-grained entropy production underestimates the true value.
- None of these sets stability, novelty and directionality as three independent properties with separate certificates.

### Rank 9. Machine-checked formalizations (capability 6)
No peer-reviewed machine-checked theory of emergence, coarse-graining-induced levels or lumpability was found, apart from the self-hits in section 0.
- **sgc-lean** (GitHub repository, 2025–26, unpublished). https://github.com/JasonShroyer/sgc-lean [V-abs, README]. A Lean 4/Mathlib library on metastability of finite Markov chains. Approximate lumpability is the leakage defect ‖(I−Π)LΠ‖ ≤ ε, now "a derived theorem, not an axiom". It includes `trajectory_closure_bound` (error O(ε·t)) and spectral-gap preservation under coarse-graining. It relies on named analysis axioms (such as `Duhamel_integral_bound` and `hidden_entropy_bounded_by_defect`). Capability 6 is partial (lumpability, not levels or novelty). Capability 5 is weak (a defect that is zero at exact lumpability).
- **Hölzl, J. & Nipkow, T.** *Markov Models*, Isabelle AFP (2012). https://isa-afp.org/entries/Markov_Models.html. Also Hölzl, "Markov chains and Markov decision processes in Isabelle/HOL", J. Automated Reasoning (2017) [V-abs]. DTMCs, CTMCs, MDPs and pCTL, plus a bisimulation lemma. No lumping or quotient theory was found.
- **Darais, D. & Van Horn, D.** "Constructive Galois connections", ICFP 2016 / JFP 2019. arXiv:1511.06965 [V-abs]. An Agda mechanization of Galois-connection abstract interpretation. Monniaux's earlier Coq mechanization is cited there. These mechanize the Rank 1 formalism, not emergence.
- **Lean Mathlib infrastructure** [V-sec]. `Quot.lift f (h : ∀ a b, r a b → f a = f b)` makes fibre-constancy the typing condition for descent to a quotient. `ClosureOperator` (Mathlib.Order.Closure) gives closure operators and their closed elements. `Function.Semiconj` covers commuting squares. These are building blocks only.

### Rank 10. Other partial hits
- **Barnett, L. & Seth, A. K. (2023).** "Dynamical independence: discovering emergent macroscopic processes in complex dynamical systems." Phys. Rev. E 108, 014304. arXiv:2106.06511 [V-abs]. A macro variable is emergent to the extent it is dynamically independent. Dynamical dependence is a transfer entropy from micro to macro (a conditional mutual information), so it is zero exactly when the macro is dynamically independent. Capability 5 partial (zero-iff defect). Capability 2 partial (an information-theoretic form of the descent condition).
- **Shalizi, C. R. & Moore, C. (2003/2024).** "What is a macrostate? Subjective observations and objective dynamics." arXiv:cond-mat/0303625; Found. Phys. 55 (2024) [V-abs]. Macrostates form the coarsest partition that is consistent with the observer's measurement and is Markovian. They are identified with causal states. Capability 1 is partial (the level is canonically fixed by the observation map plus the dynamics). Capability 2 is partial.
- **Crutchfield, J. P. (1994).** "The calculi of emergence: computation, dynamics and induction." Physica D 75, 11–54 [V-abs]. Emergence corresponds to the "innovation of new computational model classes" in hierarchical ε-machine reconstruction. Capability 4 is partial (novelty as the failure of the old model class to represent the process finitely). It is not a formal non-factorization criterion.
- **Görnerup, O. & Jacobi, M. N. (2008).** "A method for inferring hierarchical dynamics in stochastic processes." Advances in Complex Systems 11(1), 1–16. arXiv:nlin/0703034 [V-abs]. Searches for "Markov projections" under which the coarse dynamics stay Markov. Capability 2 partial.
- **Zwanzig (1961) / Mori (1965) projection operators; Chorin, Hald & Kupferman (2000)**, "Optimal prediction and the Mori–Zwanzig representation of irreversible processes", PNAS 97, 2968 [V-abs]. The projection P is the conditional expectation onto the resolved variables, an idempotent lens-then-representative map. Capability 1 is weak (resolved dynamics plus a memory term, not a fixed-point definition of levels).
- **Michel, F. & Siegle, M. (2024).** "Formal error bounds for the state space reduction of Markov chains." arXiv:2403.07618; Performance Evaluation (2024) [V-abs]. Formal transient-error bounds for aggregation. Lumpability-type conditions are "stricter than necessary" for zero error. Capability 5 partial (bounds, not a certificate calculus). Related: ε-bisimulation trace-distance bounds by Abate et al. [V-sec].
- **Liu, K. & Zhang, J. (2026).** "Generalized emergence through coarse-graining: a category-theoretic framework." arXiv:2611.29302 [V-abs]. Descriptions are categories, coarse-grainings are functors, and emergence is the improvement of an attribute along a nontrivial functor. Capability 1 weak. No closure operators, descent repairs, novelty-as-non-factorization, arrow of time, certificates or proofs.
- **Montévil, M. & Mossio, M. (2015).** "Biological organisation as closure of constraints." J. Theor. Biol. 372, 179–191 [V-abs]. **Heylighen, F. (1990).** "Relational closure: a mathematical concept for distinction-making and complexity analysis." https://pespmc1.vub.ac.be/Papers/RelClosure.html [V-abs]. Closure as the mark of a level or organisation, in conceptual or relational form. Capability 1 weak. Not tied to coarse-grained dynamics.
- **Rosas, F. E. (2025).** "Symmetries at the origin of hierarchical emergence." arXiv:2512.00984 [V-abs]. Levels come from equivariance, and the hierarchy is given by subgroups. Capability 1 weak.
- **Rosas, Mediano et al. (2020).** "Reconciling emergences." PLoS Comput. Biol. 16(12) e1008289 [V-abs]. Practical sufficient criteria for causal emergence. Capability 5 weak (a one-sided test, not a zero-iff defect).
- **Wolpert, Grochow, Libby & DeDeo (2014/2017).** "Optimal high-level descriptions of dynamical systems." arXiv:1409.7403 [V-abs]. Coarse-graining chosen by trading accuracy against computational cost. Weak on all six capabilities.

---

## 2. Coverage matrix (S = strong, P = partial, W = weak, blank = absent)

| Work | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Abstract interpretation completeness (Cousot; Giacobazzi–Ranzato–Scozzari; Ranzato–Tapparo; EGAS) | S (formal, not emergence) | S (criterion + refine + coarsen) | | | W | W (via Agda/Coq mechanizations) |
| Rosas et al. 2024 | P | P | | W | P | |
| Baez–Courser 2018 | P | P | | | | |
| Pfante et al. 2014 / Bertschinger et al. 2006 | P | P | | | P | |
| Kemeny–Snell, Paige–Tarjan, Derisavi et al., Buchholz | | S (criterion + refine) | | | | |
| Israeli–Goldenfeld 2006 | | P | | W | | |
| Butterfield 2011 | | | P (other properties) | P | | |
| Gorban 2006; Puglisi et al. 2010; Esposito 2012 | W | | P | | | |
| sgc-lean (unpublished) | | W | | | W | P |
| Barnett–Seth 2023 | | P | | | P | |
| Shalizi–Moore; Crutchfield 1994 | P / – | P / – | | – / P | | |

## 3. Gaps (no independent hit found)
- **Capability 3 as stated** (stability, novelty and directionality as three mutually independent properties, each with its own certificate and with countermodels for every pair): no hit outside the self-hits. The nearest are Butterfield's independence of emergence from reduction and supervenience, and the stochastic-thermodynamics results separating entropy production from coarse-grained Markovianity.
- **Capability 4 as a formal non-factorization criterion for dynamical levels**: only philosophical (Beth and definitional extension, via Butterfield) and informal computational-mechanics versions (Crutchfield) were found.
- **Capability 5 with pre-registration**: no emergence literature found that pairs pass/fail certificates with pre-registered predictions. Zero-iff information-theoretic defects exist (Pfante/Bertschinger, Rosas, Barnett–Seth) but are not organized as an audit calculus.
- **Capability 6**: no peer-reviewed machine-checked theory of emergent levels. The partial hits are the unpublished sgc-lean repository and generic Isabelle, Agda and Coq mechanizations of Markov chains or Galois connections.
- **A unified framework with a small fixed number of closure roles**: none found. Surveys list many closure types (informational, causal, computational, operational, organizational, closure to efficient causation, closure of constraints), but no work fixes a small set of closure roles inside one formal calculus.
- **Partial maps** in descent criteria: not explicit anywhere. The lattice-level abstract-interpretation theory covers them implicitly.

## 4. Strongest adversarial point
The abstract interpretation completeness literature (1998–2010) already contains:
- abstraction as the fixed points of an idempotent closure ρ = γ∘α;
- the exact descent equation η∘f = η∘f∘ρ, with separate source and target abstractions;
- the monotonicity "refine the source or coarsen the target preserves completeness";
- the canonical repairs "least complete extension / complete shell" (refine the source) and "complete kernel / core" (coarsen the target), with existence theorems and an adjunction;
- the partition specialization, in which stability means no block is split by pre(B), repaired by Paige–Tarjan splitting.

Any claim of novelty for capabilities 1 and 2 must cite this literature and say clearly what is added: stochastic or Markov-kernel dynamics, the emergence interpretation, the novelty and arrow-of-time certificates, and the Lean mechanization.
