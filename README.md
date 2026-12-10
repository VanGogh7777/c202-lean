# Predicting a central spin from a noisy cubic shell

This Lean formalization records two results from [the v1 manuscript](paper/C202_noisy_cubic_shell_v1.pdf). The first proves the inverse-radius prediction threshold of Theorem 1(1)–(2) for the full shell, including achievability from the strictly open negative-y face. The second proves the fixed-detector two-adic profile and singular empirical law for the actual opposite z-panels, including the arithmetic characterization of divergent radius sequences whose risk tends to the thermal floor.

The [coverage note](paper/NATIVE_COVERAGE_20261210.md) links each declaration to the printed result and specifies the models, hypotheses and limits.

## Checking

Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned by the toolchain and manifest. The `Solution` target compiles the joined proof library. The standalone `Challenge` contains the same mathematical model and the seven theorem statements selected by `comparator.json`.

```sh
lake build Solution Challenge
lake comparator --config comparator.json
```

Mark Gladden (`VanGogh7777`) is the author and responsible maintainer. The formalization was mostly written with AI assistance. The AbPh-owned Lean source, v1 PDF and coverage note are licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for proof credits and downstream terms.
