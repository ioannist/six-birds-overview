# Six Birds Theory: A Finite Calculus of Closure, Descent and Audit for Emergent Layers

This repository holds the source of the overview article, its companion supplement, and the Lean 4 developments behind the results the article marks as checked in Lean.

## Reviewing the article? Start here

```sh
git clone --branch v1.1 https://github.com/ioannist/six-birds-overview.git
cd six-birds-overview
make check CLAIM='fviii-descent fviii-repairs'   # Theorem S3 (descent test and repairs): no Mathlib: about a minute, toolchain download included
make check-theorems                              # Lean links of the numbered statements: about 30 min, 35 GiB
make check-paper                                 # every result marked † or ‡:            about 2 h 40 min, 48 GiB
```

The article marks results checked in Lean: † checked as stated, ‡ checked in a restricted form (Box 1). [`lean/PAPER_CHECKS.md`](lean/PAPER_CHECKS.md) maps every numbered statement and every marked result to its claim IDs and to the Lean declarations, with links to their source lines. The supplement ([PDF](paper/supplement/supplement.pdf)) states each checked clause and its scope in its verification index.

**Costs.** Measured from a fresh clone with a fresh Elan installation and empty caches, restricted to 8 CPU cores, with the commands exactly as written:

| Command | Wall time | Peak disk | Peak summed anonymous RSS | Peak summed RSS | Left on disk afterwards |
| --- | --- | --- | --- | --- | --- |
| `make check CLAIM='fviii-descent fviii-repairs'` | 68 s | 2.9 GiB | not sampled | 0.45 GiB (largest process; `/usr/bin/time`, warm rerun) | 2.9 GiB |
| `make check-theorems` | 26 min | 34.5 GiB | 4.4 GiB | 38 GiB | 6.1 GiB |
| `make check-paper` | 2 h 38 min | 47.8 GiB | 10.3 GiB | 48.5 GiB | 17.7 GiB |

The runs used the release tree at commit `2c2a76a`, whose Lean sources, pins and claim sets are identical to this release. The receipts of both commands at the release commit itself, run on more cores, are attached to the GitHub release. Disk includes the Lean toolchains (5.0 GiB for `check-theorems`, 15.4 GiB for `check-paper`). Memory figures are sums over all processes of the run, sampled periodically (every 15 to 55 seconds). Summed RSS includes the Mathlib library files each Lean process maps into memory; those pages are file-backed and reclaimable, while anonymous RSS is memory the builds allocate. The runs do not establish a minimum RAM; on a 16 GiB laptop, `PAPER_JOBS=1` is the fallback if builds start to swap. Each project unpacks its own copy of its pinned Mathlib (about 7 GB), so the commands remove each project's dependency checkouts and build products once its check finishes; the receipt and logs stay. Reruns reuse the installed toolchains and the cached Mathlib archives; with default cleanup, Lake fetches its pinned Git packages again. For an offline rerun, first run the same command with `L4_KEEP_BUILDS=1`, then rerun it with `L4_OFFLINE=1`. Downloads come from GitHub (Elan, Lean toolchains, Lake packages) and from Mathlib's prebuilt cache. Results from older Lean and Mathlib versions are kept on the versions they were proved with, so `check-paper` fetches six Lean toolchains and five Mathlib releases. The number of parallel builds is a heuristic from the host's available CPUs and memory (at most four; two CPUs and 6 GiB per build). It does not see container quotas: in a container or on a constrained machine, set `PAPER_JOBS=1`.

**Requirements.** [Elan](https://github.com/leanprover/elan) with its `bin` directory on your `PATH`, Python 3.11 or later, GNU Make and `git`. Tested on Linux (x86-64); macOS is untested. Run one command at a time per checkout, from the repository root.

**What a pass means.** The command builds the Lean modules that define the selected declarations, prints the transitive axioms of each declaration (saved in `axioms.log`), and compares them with `lean/expected_axioms.json`. A pass means every selected declaration compiles, none depends on `sorry`, and each uses exactly the recorded axioms. Most use only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. Some finite computations trust compiled evaluation: depending on the Lean version, the recorded profile lists `Lean.ofReduceBool` and `Lean.trustCompiler` or declaration-specific `native_decide` axiom hooks. The run ends with a `PASS` or `FAIL` line and writes a receipt under `lean/receipts/` that lists every checked declaration and the digest of the selected claim set. The receipt establishes compilation and the recorded axiom profile of each declaration; whether a declaration says what the article claims is for the reader to judge, with the verification index and `lean/PAPER_CHECKS.md` as the guide.

**What is selected.** `make check-theorems` checks the Lean declarations linked to clauses of the article's numbered statements; the verification index identifies the checked clauses and their scope, and other clauses rest on written proofs (S4 and S5 have no Lean link). `make check-paper` checks the declarations behind every † and ‡ mark: in the text, statements, tables, figure captions and boxes. Both sets are listed in [`lean/paper_checks.json`](lean/paper_checks.json), generated from the annotated article source.

The first Qeios version of the article names release `v1.0` and `make verify`; later versions name release v1.1, which has the same Lean sources and adds the commands above. `make verify` remains (see the full archive below).

## Build the article

```sh
make paper
```

This needs a TeX distribution with `latexmk`. It writes `paper/manuscript/main.pdf` and `paper/supplement/main.pdf`.

## Repository contents

| Path | Contents |
|---|---|
| `paper/manuscript/` | LaTeX source of the article (`main.tex`) |
| `paper/supplement/` | LaTeX source and PDF of the supplement: program map, manifestation inventory, verification index |
| `lean/` | The formal developments (`vendor/`), build projects (`projects/`), pinned inputs, provenance records and recorded axiom profiles |
| `lean/PAPER_CHECKS.md` | Map from the article's statements and marks to claims and declarations |
| `paper/prep/coverage/lean_claims.csv` | The ledger of all claims that `make verify` checks |
| `paper/prep/prior_art/` | The prior-art search record cited in the supplement: capability searches, blind search, verdicts, and the originator table |

## All check units

```sh
make checks                                  # list every unit with its claims, command, time and disk
make check UNIT=z23097904-f8f0a5ad           # one unit
make check CLAIM=fviii-repairs               # one claim (several: CLAIM='a b')
make check-inputs                            # check the pinned inputs without running Lean
```

The table lists every unit. "Selected by" shows which paper-level command selects at least one of the unit's claims; "Ledger only" units back records from the source papers that the article does not mark. Time and disk refer to the unit's own command, measured from a fresh clone with installed toolchains, 8 Lean workers and a 64-core machine. Times marked "est." were not measured alone: most reuse whole-project times from a shared-cache run with start-up and disk allowances, and the `cosmo-native` figure extrapolates an interrupted run; `lean/checks.json` records each basis. Module counts cover the vendored Lean imports of each build, excluding Mathlib.

Each build uses the available CPUs divided by the number of parallel builds, at most eight Lean workers. Set `L4_LEAN_THREADS` to override this, `PAPER_JOBS` for the number of parallel builds in the paper-level commands (default: chosen from CPUs and memory), or `L4_JOBS` for the other commands (default 1). Use `L4_OFFLINE=1` when the toolchains, packages and caches are already present.

<!-- BEGIN GENERATED CHECK UNITS -->

| Unit and claim locators | Command | Selected by | Vendored modules | Cold time | Peak disk |
| --- | --- | --- | ---: | --- | --- |
| **Monotile: contact atlas and seeds**<br>`chair-atlas` (Abstract, Box 2, §1.1, §10.1)<br>`chair-symmetry-seeds` (§10.2) | `make check UNIT=chair-contact` | `check-paper` (1 of 2) | 5 | 9.1 min | 8.2 GiB |
| **Monotile: assembly and symmetry**<br>`chair-assembly` (Box 1, §1.1, §10.2)<br>`chair-hierarchy` (§10.2)<br>`chair-homochiral` (§10.2) | `make check UNIT=chair-assembly` | `check-paper` (3 of 3) | 77 | 30.9 min | 8.9 GiB |
| **Born: carrier and trace representation**<br>`born-carrier` (§10.2)<br>`born-trace` (Abstract, §10.2) | `make check UNIT=born-core` | `check-paper` (2 of 2) | 26 | 5.6 min | 8.0 GiB |
| **Born: finite census**<br>`born-census-maximum` (§10.2)<br>`born-census-probability` (§10.2)<br>`born-census-state` (§10.2) | `make check UNIT=born-census` | `check-paper` (3 of 3) | 286 | 34.8 min | 10.4 GiB |
| **To Set a Stone with Six Birds: The Free and Purchased Parts of ZFC**<br>`zfc-adjoining-predicates` (Supplement, verification index)<br>`zfc-choice-finite` (Ledger only)<br>`zfc-forcing-finite` (Supplement, verification index)<br>`zfc-genericity-controls` (Supplement, verification index)<br>`zfc-hf-closure` (Abstract, §10.3)<br>`zfc-idempotence` (Abstract, §10.3)<br>`zfc-quotient` (Abstract, §10.3)<br>`zfc-recognition` (Supplement, verification index) | `make check UNIT=z20712822-8055f6f5` | `check-paper` (3 of 8) | 7 | 46.7 s | 468.1 MiB |
| **Holonomy with Memory in Six Birds Theory: Predictive Quotients, Witnesses, and Fixed-Support Route Transport**<br>`holonomy-loop-action` (§6.6)<br>`holonomy-loop-witness` (§6.6)<br>`holonomy-predictive-transport` (§6.6)<br>`holonomy-transport` (§6.6)<br>`holonomy-witness` (§3.4) | `make check UNIT=z22335922-572d6018` | `check-paper` (5 of 5) | 7 | 53.4 s | 466.8 MiB |
| **Six Birds Foundations II: Admissibility, Meta-Theory, and the Exact-Six Program**<br>`fii-exact-six` (Abstract, §1, §12.1, §2.3)<br>`fii-lens` (Supplement, verification index)<br>`fii-lower-bounds` (Supplement, verification index)<br>`fii-p1` (Supplement, verification index)<br>`fii-p5` (Supplement, verification index)<br>`fii-p6` (Supplement, verification index)<br>`fii-running-statuses` (Supplement, verification index)<br>`fii-split` (Supplement, verification index)<br>`fii-trace-check` (Supplement, verification index)<br>`fii-trace-replay` (Supplement, verification index) | `make check UNIT=z19672277-d066b532` | Ledger only | 10 | 52.5 s | 471.6 MiB |
| **Six Birds Foundations II: Admissibility, Meta-Theory, and the Exact-Six Program**<br>`fii-five-families` (Abstract, §1)<br>`fii-six-edits` (Abstract, §1, §4.3)<br>`fii-two-bases` (Supplement, verification index) | `make check UNIT=z19672277-1c282b2c` | `check-paper` (1 of 3) | 43 | 4.7 min | 7.9 GiB |
| **Six Birds: No-Go Theorems for Audited Emergence**<br>`ng-affinity` (Table 2, §5.3)<br>`ng-bounded-interface` (Table 2, §5.2, §5.2 (S8))<br>`ng-contraction` (Table 2, §5.1, §5.1 (S7))<br>`ng-deficit` (Table 2, §5.5)<br>`ng-dpi` (Abstract, Table 2, §1, §2.3, §2.4, §5.3, §5.3 (S9))<br>`ng-forest` (Table 2, §5.3)<br>`ng-idempotence` (Table 2, §3.2 (S2))<br>`ng-protocol` (Table 2, §5.3, §5.4) | `make check UNIT=z19187776-cdf5e225` | `check-theorems` (4 of 8), `check-paper` (8 of 8) | 12 | 3.0 min | 7.8 GiB |
| **Six Birds Protocol Trap: Holonomy Without Entropy Production**<br>`protocol-biased-clock` (Supplement, verification index)<br>`protocol-canonical-reversibility` (§5.4)<br>`protocol-noncommuting` (§5, §5.4)<br>`protocol-noncommuting-epr` (§5.4)<br>`protocol-path-rate` (§5.3)<br>`protocol-path-rate-consequences` (§5.3)<br>`protocol-random-scan` (§5, §5.4)<br>`protocol-strobe-support` (§5.4) | `make check UNIT=z18906901-2bf8c1a5` | `check-paper` (7 of 8) | 11 | 4.4 min | 7.8 GiB |
| **Six Birds Foundations III: A Finite Audited Interaction Calculus for SBT**<br>`fiii-downward-converse` (§6.1)<br>`fiii-drive` (§5.3, §5.3 (S9))<br>`fiii-no-total-algebra` (§2.4)<br>`fiii-noncommuting-completions` (§6.1)<br>`fiii-rotating-audit` (§6.1)<br>`fiii-saturation` (§3.2 (S2))<br>`fiii-strict-extension` (§2.4, §3.3, §5.2, §5.2 (S8)) | `make check UNIT=z20124594-438aaaf6` | `check-theorems` (3 of 7), `check-paper` (5 of 7) | 14 | 48.9 s | 472.0 MiB |
| **One Word Against Two: The Complexity of Revising Markov Laws Under Held Tests**<br>`one-word-fixed-profile` (Ledger only)<br>`one-word-signed-core` (Supplement, verification index) | `make check UNIT=z24494013-efc5f7c8` | Ledger only | 26 | 4.7 min | 7.8 GiB |
| **To Throw a Stone with Six Birds: On Agents and Agenthood**<br>`throw-viability` (Ledger only) | `make check UNIT=z18439736-b706ffb6` | Ledger only | 1 | 2.8 min | 7.7 GiB |
| **To Flatten a Stone with Six Birds: Critical Pairs, Holonomy, and Confluence in Rewriting Systems**<br>`flatten-confluence-why` (Table 5)<br>`flatten-flatness` (Ledger only)<br>`flatten-normal-forms` (Table 5) | `make check UNIT=z19061344-11a384d9` | `check-paper` (2 of 3) | 3 | 47.5 s | 466.6 MiB |
| **Cosmological Constant: finite bounds and models**<br>`cosmo-adequacy` (Table 5)<br>`cosmo-allocation-shift` (Table 5)<br>`cosmo-fixed-support-prior` (Ledger only)<br>`cosmo-gauge` (Ledger only)<br>`cosmo-mediator` (Ledger only)<br>`cosmo-no-pinch` (Ledger only)<br>`cosmo-price` (Table 5)<br>`cosmo-smooth-prior` (Ledger only)<br>`cosmo-window` (Ledger only) | `make check UNIT=cosmo-light` | `check-paper` (3 of 9) | 78 | 11.5 min | 8.1 GiB |
| **Cosmological Constant: finite and limiting readout obstructions**<br>`cosmo-readout` (Ledger only) | `make check UNIT=cosmo-ground` | Ledger only | 1330 | 1.8 h | 19.0 GiB |
| **Cosmological Constant: native cyclic return and ground audits**<br>`cosmo-orbits` (Ledger only) | `make check UNIT=cosmo-native` | Ledger only | 3093 | ≈ 5.5 h (est.) | ≈ 30.0 GiB (est.) |
| **A Six Birds' Eye View of Dark Energy: Closure, Route Mismatch, and Audits for Apparent Acceleration**<br>`dark-energy-descent` (Table 5)<br>`dark-energy-false-alarm` (Supplement, verification index)<br>`dark-energy-two-patch` (Ledger only) | `make check UNIT=z18494479-42825136` | `check-paper` (1 of 3) | 4 | ≈ 53.0 s (est.) | ≈ 512.0 MiB (est.) |
| **Self-Dual Trace Confinement: A Six Birds Structural Law for Formed Closures Under Involutive Self-Duality**<br>`sdtc-membrane` (§7.1) | `make check UNIT=z20713516-89195a59` | `check-paper` (1 of 1) | 15 | ≈ 5.1 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Foundations V: Endogenous Closure — A Catalog of Structural Laws for Living, Cognitive, and Social Systems**<br>`fv-e1-clock` (§7.2)<br>`fv-e13-transport` (§7.2)<br>`fv-e3` (Table 3, §7.2) | `make check UNIT=z22248766-e9ec6abf` | `check-paper` (3 of 3) | 30 | ≈ 1.6 min (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds Foundations VI: A Catalog of Dynamical Structural Laws**<br>`fvi-collatz-split` (Table 3, §7.3) | `make check UNIT=z22254288-624b7f17` | `check-paper` (1 of 1) | 1 | ≈ 55.0 s (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds Foundations VII: Lawful Theory Interaction**<br>`fvii-access-record` (§6.3)<br>`fvii-admission` (§6.3)<br>`fvii-admission-local` (§6.3)<br>`fvii-disabling` (§6.3)<br>`fvii-disabling-terminals` (§6.3)<br>`fvii-split-criterion` (Ledger only)<br>`fvii-strict-join` (§5.2) | `make check UNIT=z22254856-741e8f35` | `check-paper` (5 of 7) | 23 | ≈ 1.2 min (est.) | ≈ 512.0 MiB (est.) |
| **Glass Is an Unclosed Layer: Kovacs Memory as Predictive-Quotient Residue**<br>`glass-kovacs-table` (Ledger only)<br>`glass-stop-table` (Ledger only)<br>`glass-witness-core` (Ledger only) | `make check UNIT=z22911308-fcf2370a` | Ledger only | 20 | ≈ 1.1 min (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds for Incompleteness: Fixed Packages, Package Change, and Conditional Arithmetic Lift**<br>`incompleteness-canonical-lift` (Supplement, verification index)<br>`incompleteness-guarded-controls` (Ledger only)<br>`incompleteness-guarded-ea` (Supplement, verification index)<br>`incompleteness-ledger-boundary` (Supplement, verification index)<br>`incompleteness-switch-ledger` (§9.3)<br>`incompleteness-switch-sharpness` (§9.3) | `make check UNIT=z19201834-d022a572` | `check-paper` (2 of 6) | 14 | ≈ 3.5 min (est.) | ≈ 8.0 GiB (est.) |
| **Hiddenness as a Structural Law of Emergence**<br>`hiddenness-core` (§3.4) | `make check UNIT=z20713576-29be74ce` | Ledger only | 49 | ≈ 1.1 min (est.) | ≈ 512.0 MiB (est.) |
| **Persistence of SPT-Legality from Channelized Feasibility in a Multiscale Hilbert/Cell Model**<br>`spt-cellwise-defect` (Table 5)<br>`spt-persistence` (Table 5)<br>`spt-static` (Table 5) | `make check UNIT=z23118446-a5b79346` | `check-paper` (3 of 3) | 2 | ≈ 3.6 min (est.) | ≈ 8.0 GiB (est.) |
| **To XOR a Stone with Six Birds: Closure Diagnostics for Emergent Bits, Gates, and Booleanity**<br>`xor-cnot-core` (Table 5)<br>`xor-quotient-core` (Ledger only)<br>`xor-set-core` (Ledger only) | `make check UNIT=z18919369-343cb0b8` | `check-paper` (1 of 3) | 3 | ≈ 52.0 s (est.) | ≈ 512.0 MiB (est.) |
| **Why Mathematics Even Works: root saturation and instrument claims**<br>`wmew-license` (§9.1)<br>`wmew-permission` (§9.1)<br>`wmew-root` (§9.1, §9.1 (S14))<br>`wmew-root-degree` (§9.1, §9.1 (S14)) | `make check UNIT=wmew-root` | `check-theorems` (2 of 4), `check-paper` (4 of 4) | 55 | ≈ 6.4 min (est.) | ≈ 8.0 GiB (est.) |
| **Why Mathematics Even Works: certificate classes and strengthened hypotheses**<br>`wmew-essential` (§9.1)<br>`wmew-four-certificates` (§9.1)<br>`wmew-root-hypotheses` (§9.1) | `make check UNIT=wmew-certificates` | `check-paper` (3 of 3) | 167 | ≈ 6.4 min (est.) | ≈ 8.0 GiB (est.) |
| **Reflexive SBT and Anti-Localization**<br>`reflexive-cell-trace` (Supplement, verification index) | `make check UNIT=z23184179-7d80f261` | Ledger only | 2 | ≈ 3.7 min (est.) | ≈ 8.0 GiB (est.) |
| **To Lay a Stone with Six Birds: Finite-State Semantics for Packaging, Directionality, and Coarse-Graining**<br>`lay-affinity-walk` (§5.3)<br>`lay-compilation` (Box 2, §10.1, §12.1, §6.4)<br>`lay-compilation-obstructions` (§6.4)<br>`lay-protocol` (§5.4)<br>`lay-protocol-strictness` (§5.4) | `make check UNIT=z23131874-d3d6b326` | `check-paper` (5 of 5) | 40 | ≈ 4.4 min (est.) | ≈ 8.0 GiB (est.) |
| **Adequacy Residuals: measurement and residual bounds**<br>`adequacy-measurement-capacity` (§9.3)<br>`adequacy-residual` (§9.3)<br>`adequacy-residual-capacity` (§9, §9.3) | `make check UNIT=adequacy-core` | `check-paper` (3 of 3) | 19 | ≈ 5.3 min (est.) | ≈ 8.0 GiB (est.) |
| **Adequacy through Needles: delivery and repair**<br>`aor-adjunction-laws` (§6.5)<br>`aor-budget` (Box 2, §10.1, §6.5)<br>`aor-gluing` (§6.5)<br>`aor-reflection` (§6.5)<br>`needle-dictionary-repair` (§9.3)<br>`needle-dissolution` (Supplement, verification index) | `make check UNIT=needles-aor` | `check-paper` (5 of 6) | 97 | ≈ 5.3 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds for Neutrino Mass: Lens-Swap Stability and Packaging Audits**<br>`neutrino-allocation` (Table 5)<br>`neutrino-boundary` (Ledger only) | `make check UNIT=z23161612-9700f800` | `check-paper` (1 of 2) | 4 | ≈ 3.8 min (est.) | ≈ 8.0 GiB (est.) |
| **To Become a Stone with Six Birds: A Physics is A Theory**<br>`become-dynamics` (Table 5) | `make check UNIT=z18412130-57dccb9e` | `check-paper` (1 of 1) | 2 | ≈ 3.2 min (est.) | ≈ 8.0 GiB (est.) |
| **A Six Birds' Eye View of Quantum Theory: Operational Closure Semantics for Measurement, Contextuality, and Record Stability**<br>`quantum-contextuality` (Supplement, verification index)<br>`quantum-full-dephasing-cp` (Supplement, verification index)<br>`quantum-pinching` (Table 5)<br>`quantum-route-diagnostic` (Supplement, verification index) | `make check UNIT=z18608832-3046d7f5` | `check-paper` (1 of 4) | 4 | ≈ 5.2 min (est.) | ≈ 8.0 GiB (est.) |
| **To Cast a Stone with Six Birds: A Closure-Deficit Account of Randomness under Packaging and Budget**<br>`cast-kl-bridge` (Table 5) | `make check UNIT=z18926432-f8e67a50` | `check-paper` (1 of 1) | 1 | ≈ 4.6 min (est.) | ≈ 8.0 GiB (est.) |
| **To Plot a Stone with Six Birds: Constructing and Auditing Emergent Geometry from Markov Dynamics**<br>`plot-geometry-anchors` (Ledger only)<br>`plot-learned-obstruction` (Table 5)<br>`plot-path-metric` (Ledger only)<br>`plot-persistence` (Ledger only) | `make check UNIT=z18494974-d5089eec` | `check-paper` (1 of 4) | 9 | ≈ 3.6 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified V: The Cost of Access**<br>`verified-v` (Table 4, §8.2)<br>`verified-v-and-control` (Ledger only)<br>`verified-v-typed-failure` (Ledger only) | `make check UNIT=z23097918-90807fa6` | `check-paper` (1 of 3) | 15 | ≈ 4.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified VII: finite coverage**<br>`verified-vii-coverage` (§4.2) | `make check UNIT=verified-vii-coverage` | Ledger only | 11 | ≈ 15.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified VII: finite rank and minimum bases**<br>`verified-vii-rank` (Ledger only) | `make check UNIT=verified-vii-rank` | Ledger only | 50 | ≈ 15.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified VII: Formation and Explanation**<br>`verified-vii-descent` (Table 4, §8.2)<br>`verified-vii-nonidentifiability` (Table 4, §8.2)<br>`verified-vii-pipeline` (Ledger only)<br>`verified-vii-realization` (Box 2, §10.1, §12.1) | `make check UNIT=z23097927-169d9d73` | `check-paper` (3 of 4) | 21 | ≈ 1.1 min (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds Verified VIII: Flattening and Enablement**<br>`verified-viii-growth` (Table 4, §12.2, §8.3)<br>`verified-viii-host-prefixes` (Table 4, §8.3) | `make check UNIT=z23097929-8f7e5537` | `check-paper` (2 of 2) | 20 | ≈ 1.3 min (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds Verified VIII: Flattening and Enablement**<br>`verified-viii-cycle` (Figure 5, §8.3)<br>`verified-viii-cycle-charge` (Figure 5, §8.3)<br>`verified-viii-enablement` (Figure 5, Table 4, §8.3) | `make check UNIT=z23097929-f4d54cba` | `check-paper` (3 of 3) | 31 | ≈ 7.5 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Foundations VIII: A Typed Calculus of Coarse-Graining**<br>`fviii-autonomy-core` (§5, §6.2)<br>`fviii-descent` (Abstract, Figure 2, §2.1, §3.3, §3.3 (S3))<br>`fviii-exchange` (§6.2)<br>`fviii-least-coarsening` (§6.2)<br>`fviii-repairs` (Abstract, Box 2, §2.4, §3.3, §3.3 (S3)) | `make check UNIT=z23097904-f8f0a5ad` | `check-theorems` (2 of 5), `check-paper` (5 of 5) | 17 | ≈ 53.0 s (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds Verified IX: Closed Networks**<br>`verified-ix` (Supplement, verification index) | `make check UNIT=z23097931-76b54ff6` | Ledger only | 69 | ≈ 19.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified X: Wholes That Grow Each Other**<br>`verified-x-admitted-dynamics` (§8.3)<br>`verified-x-law` (Table 4, §8.3, §8.3 (S12)) | `make check UNIT=z23097933-cfeeceb0` | `check-theorems` (1 of 2), `check-paper` (2 of 2) | 12 | ≈ 4.4 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified X: Wholes That Grow Each Other**<br>`verified-x-genesis` (Ledger only)<br>`verified-x-stocked-endpoint` (Ledger only) | `make check UNIT=z23097933-3a332f40` | Ledger only | 128 | ≈ 26.1 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified XI: empty generation and siphons**<br>`verified-xi-empty` (Table 4, §8.3)<br>`verified-xi-siphon` (§8.3) | `make check UNIT=verified-xi-reachability` | `check-paper` (2 of 2) | 25 | ≈ 13.8 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified XI: carriage and realized reachability**<br>`verified-xi-core` (Table 4, §8.3)<br>`verified-xi-pinwheel` (Ledger only)<br>`verified-xi-realized-siphons` (§8.3)<br>`verified-xi-transversal` (§8.3) | `make check UNIT=verified-xi-carriage` | `check-paper` (3 of 4) | 134 | ≈ 13.8 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified XII: The Geometry of Access**<br>`verified-xii-access` (Table 4, §8.5) | `make check UNIT=z23097937-bf88d3b6` | `check-paper` (1 of 1) | 167 | ≈ 12.0 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified XIII: Time, Charge and Currency**<br>`verified-xiii-atlas-conservation` (Supplement, verification index)<br>`verified-xiii-ledger` (Table 4, §8.5) | `make check UNIT=z23097941-f794d9c1` | `check-paper` (1 of 2) | 215 | ≈ 16.0 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified XIV: Objectivity Without Finality**<br>`verified-xiv-identify` (Table 4, §8.4, §8.4 (S13))<br>`verified-xiv-transport` (Table 4, §8.4, §8.4 (S13)) | `make check UNIT=z23097944-e65b2a3c` | `check-theorems` (2 of 2), `check-paper` (2 of 2) | 309 | ≈ 14.6 min (est.) | ≈ 8.0 GiB (est.) |
| **Building What a Proof Needs: A Method for Constructing Leverage Layers**<br>`lev-accounting` (§9.2)<br>`lev-accounting-composition` (§9.2)<br>`lev-board` (§9.2)<br>`lev-composition` (Abstract, §1.1, §9.2)<br>`lev-controls` (§9.2)<br>`lev-ladder` (Abstract, §1.1, §9.2, §9.2 (S15))<br>`lev-shortcuts` (§9.2)<br>`lev-soundness` (Abstract, §1.1, §9.2, §9.2 (S15)) | `make check UNIT=z23097946-3c123283` | `check-theorems` (2 of 8), `check-paper` (7 of 8) | 326 | ≈ 16.1 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified I: Layer Receipts and Purchase Laundering**<br>`verified-i` (Table 4, §8.1)<br>`verified-i-capitalization` (§8.1)<br>`verified-i-single-defects` (§8.1) | `make check UNIT=z23097907-2398c847` | `check-paper` (3 of 3) | 25 | ≈ 1.0 min (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds Verified XVI: Quantitative Closure Certificates**<br>`verified-xvi-separation` (Supplement, verification index) | `make check UNIT=z23589069-669a7555` | Ledger only | 88 | ≈ 8.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified XVI: optimal envelopes**<br>`verified-xvi-optimum` (Ledger only) | `make check UNIT=verified-xvi-optimum` | Ledger only | 21 | ≈ 15.2 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified XVI: Quantitative Closure Certificates**<br>`verified-xvi-attainment` (Figure 6, §8.4)<br>`verified-xvi-retention` (Figure 6, Table 4, §8.4) | `make check UNIT=z23589069-1b9244b3` | `check-paper` (2 of 2) | 83 | ≈ 10.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Foundations VIII: A Typed Calculus of Coarse-Graining**<br>`fviii-product` (§6.2, §6.2 (S10))<br>`fviii-tower` (§6.2) | `make check UNIT=z23097904-392c3828` | `check-theorems` (1 of 2), `check-paper` (2 of 2) | 24 | ≈ 6.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified II: The Memory Monoid**<br>`verified-ii-collision` (Supplement, verification index)<br>`verified-ii-generation` (Figure 4, §8.1)<br>`verified-ii-taxonomy` (Table 4, §8.1)<br>`verified-ii-universality` (§8.1) | `make check UNIT=z23097911-dba75e79` | `check-paper` (3 of 4) | 27 | ≈ 4.7 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified III: When Audits Survive**<br>`verified-iii` (§5.1)<br>`verified-iii-closed-class` (Supplement, verification index)<br>`verified-iii-support` (§5.1) | `make check UNIT=z23097913-252c1810` | `check-paper` (2 of 3) | 34 | ≈ 7.2 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified VI: interface prices and purchase receipts**<br>`verified-vi` (Ledger only)<br>`verified-vi-historical-price-pair` (Supplement, verification index)<br>`verified-vi-price-calibration` (Ledger only)<br>`verified-vi-purchase` (Supplement, verification index)<br>`verified-vi-purchase-holonomy` (Ledger only)<br>`verified-vi-shadow-price` (Ledger only) | `make check UNIT=verified-vi-interface` | Ledger only | 126 | ≈ 3.5 min (est.) | ≈ 8.0 GiB (est.) |
| **Verified VI: Pareto fronts and structural quotes**<br>`verified-vi-front-calculus` (Table 4, §12.2, §8.1)<br>`verified-vi-profile-encodings` (§12.2)<br>`verified-vi-quote-incomparability` (Table 4, §8.1) | `make check UNIT=verified-vi-pareto` | `check-paper` (2 of 3) | 29 | ≈ 8.9 min (est.) | ≈ 8.0 GiB (est.) |
| **Six Birds Verified IV: Tolerance and Surrogates**<br>`verified-iv` (Figure 2, Table 4, §8.2)<br>`verified-iv-equality` (§8.2)<br>`verified-iv-representative` (§8.2)<br>`verified-iv-squared-necessity` (§8.2) | `make check UNIT=z23097916-da79ff88` | `check-paper` (4 of 4) | 23 | ≈ 1.0 min (est.) | ≈ 512.0 MiB (est.) |
| **Six Birds: Foundations of Emergence Calculus**<br>`fi-closure` (Ledger only)<br>`fi-packaging` (Ledger only)<br>`fi-splitting` (§3.1 (S1)) | `make check UNIT=z18365948-76fa333b` | `check-theorems` (1 of 3), `check-paper` (1 of 3) | 2 | ≈ 3.8 min (est.) | ≈ 8.0 GiB (est.) |
| **To Notch a Stone with Six Birds: Time as a Theory Artifact of Order, Measure, and Arrow**<br>`notch-holonomy` (Table 5) | `make check UNIT=z18495362-30cc59a8` | `check-paper` (1 of 1) | 1 | ≈ 3.4 min (est.) | ≈ 8.0 GiB (est.) |
| **To Wake a Stone with Six Birds: Audited Life-Like Signatures in Toy Substrates**<br>`wake-clock` (Table 5) | `make check UNIT=z18394535-196c69f7` | `check-paper` (1 of 1) | 1 | ≈ 52.0 s (est.) | ≈ 512.0 MiB (est.) |
| **To Count a Stone with Six Birds: A Mathematics is A Theory**<br>`count-derivations` (Supplement, verification index)<br>`count-descent` (Ledger only)<br>`count-difference` (Ledger only)<br>`count-limit` (Ledger only) | `make check UNIT=z18402003-c4f9e7ad` | Ledger only | 3 | ≈ 3.5 min (est.) | ≈ 8.0 GiB (est.) |
| **To Spend a Stone with Six Birds: Currency-Constraint Duality and Shadow Prices Across Closure Layers**<br>`spend-gibbs-duality` (§6.6) | `make check UNIT=z18926770-p2spend` | `check-paper` (1 of 1) | 2 | ≈ 4.6 min (est.) | ≈ 8.0 GiB (est.) |
| **To Chart a Stone with Six Birds: Emergence Phase Diagrams for Effective Theories in Control Space**<br>`chart-stage-iteration` (§6.2) | `make check UNIT=z19038291-p2chart` | `check-paper` (1 of 1) | 1 | ≈ 51.0 s (est.) | ≈ 512.0 MiB (est.) |
| **Foundations IV: surjective descent and duality fixity**<br>`fiv-duality-fixity` (Table 3, §7.1)<br>`fiv-surjective-descent` (Table 3, §7.1) | `make check UNIT=fiv-transport` | `check-paper` (2 of 2) | 2 | ≈ 3.4 min (est.) | ≈ 8.0 GiB (est.) |
| **Foundations IV: closure, reality and the retained F53 equivalence**<br>`fiv-cer-converse` (Table 3, §11, §7.1, §7.1 (S11))<br>`fiv-cer-direct` (Table 3, §11, §7.1, §7.1 (S11))<br>`fiv-f53-retained` (Table 3) | `make check UNIT=fiv-boundary` | `check-theorems` (2 of 3), `check-paper` (3 of 3) | 59 | ≈ 3.4 min (est.) | ≈ 8.0 GiB (est.) |
| **Strict Theory Extension on a Lawful Continuous Cantor Shell**<br>`cantor-growth-blindness` (§5.2)<br>`cantor-reference-zero-gap` (Supplement, verification index)<br>`cantor-strict-extension` (§12.2, §5.2) | `make check UNIT=z19189352-p2cantor` | Ledger only | 19 | ≈ 16.1 min (est.) | ≈ 8.0 GiB (est.) |
| **To Classify a Stone with Six Birds: Primitive Activation and Observable Separation of Layer-Birth Classes**<br>`classify-qu-idempotence` (Supplement, verification index) | `make check UNIT=z19047664-closurelean` | Ledger only | 2 | ≈ 52.0 s (est.) | ≈ 512.0 MiB (est.) |
| **Written and computational context**<br>`born-rerun` (Ledger only)<br>`cosmo-flow` (Ledger only)<br>`cosmo-invariant-prior` (Ledger only)<br>`create-held-out` (Ledger only)<br>`fii-proxy-limits` (Supplement, verification index)<br>`fii-recognition` (Ledger only)<br>`fviii-autonomy-count` (Supplement, verification index)<br>`handedness-minima` (Ledger only)<br>`institutions-exact` (Ledger only)<br>`lev-elimination` (Ledger only)<br>`ng-averaging` (Supplement, verification index)<br>`ng-entropy-budget` (Supplement, verification index)<br>`ng-noisy-channel` (Supplement, verification index)<br>`ng-positive-tolerance` (Supplement, verification index)<br>`ng-stationary-tolerance-ball` (Supplement, verification index)<br>`one-word-complexity` (Ledger only)<br>`one-word-lp` (Ledger only)<br>`protocol-general-decomposition` (Ledger only)<br>`quantum-general-pinching-cp` (Ledger only)<br>`reflexive-ladder` (Ledger only)<br>`three-stones-outcome` (Ledger only)<br>`zfc-infinitary` (Ledger only) | Context only | — | 0 | — | — |

<!-- END GENERATED CHECK UNITS -->

## The full archive

`make verify` builds and sweeps all 65 vendored projects. It additionally checks ledger records beyond the article; the paper-level commands above select the declarations supporting the article's marked results and numbered statements. **Warning:** the full archive is long. The cosmological-constant project alone (units `cosmo-ground` and `cosmo-native`, both ledger only) took 1.8 hours for `cosmo-ground`, and `cosmo-native` was stopped after 5.2 hours and 27.5 GiB with 10 of its 8,757 build steps left, both with 8 Lean workers on the 64-core machine.

```sh
make verify
```

On Linux, maintainers can use Bubblewrap, strace and Elan to audit filesystem access from a fresh clone of committed HEAD. Set `L4_REVIEW_PARENT` to an existing directory on a spacious scratch drive. The clone, trace and receipts remain there for inspection.

```sh
L4_REVIEW_PARENT="$SCRATCH/six-birds-overview" lean/plain_clone_check.sh UNIT=cosmo-light
```

`CLAIM=<id>` or `PROJECT=<id>` selects another audit scope. Running the script with no scope traces the full build, which takes days. The auditor rejects attempted file access outside the clone and the allowed toolchain, cache and system mounts.

## Maintenance

With the timing tools and catalogue committed, record a cold measurement on a Linux scratch drive using:

```sh
python3 -B lean/time_checks.py --scratch-parent "$SCRATCH/six-birds-overview" --threads 8 --unit cosmo-light
```

Omit `--unit` to time all runnable units serially. Each unit gets a fresh clone and empty Mathlib and XDG caches. Timings include cache downloads, build and axiom sweep. The harness records clone time separately, reuses installed Elan toolchains and samples the peak disk allocation of the checkout, caches and logs. It updates this table after each successful run. Use `make checks-docs` to regenerate the table after editing the catalogue.

## License

Released under the Creative Commons Attribution 4.0 International License (CC BY 4.0); see `LICENSE`.

## Citation

Ioannis Tsiokos, *Six Birds Theory: A Finite Calculus of Closure, Descent and Audit for Emergent Layers*, Qeios (forthcoming).
