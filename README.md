# Six Birds Theory: A Finite Calculus of Closure, Descent and Audit for Emergent Layers

This repository holds the source of the overview article, its companion supplement, and the formal (Lean 4) developments behind the article's marked results.

| Path | Contents |
|---|---|
| `paper/manuscript/` | LaTeX source of the article (`main.tex`) |
| `paper/supplement/` | LaTeX source of the supplement: program map, manifestation inventory, verification index |
| `lean/` | The formal developments, pinned build inputs, provenance records and recorded axiom profiles |
| `paper/prep/coverage/lean_claims.csv` | The ledger of claims that `make verify` checks |
| `paper/prep/prior_art/` | The prior-art search record cited in the supplement: capability searches, blind search, verdicts, and the originator table |

## Build the article

```sh
make paper
```

This needs a TeX distribution with `latexmk`. It writes `paper/manuscript/main.pdf` and `paper/supplement/main.pdf`.

## Check the formal developments

```sh
make verify
```

This builds each Lean project with its pinned toolchain, and checks that the axiom profile of every cited declaration matches its record in `lean/expected_axioms.json`. It needs Elan.

`lean/plain_clone_check.sh` repeats the build from a plain clone of the committed `HEAD`. It runs on Linux and needs Bubblewrap, `strace` and Elan.

The article cites the release tagged `v1.0`; check it out before building or verifying.

## License

Released under the Creative Commons Attribution 4.0 International License (CC BY 4.0); see `LICENSE`.

## Citation

Ioannis Tsiokos, *Six Birds Theory: A Finite Calculus of Closure, Descent and Audit for Emergent Layers*, Qeios (forthcoming).
