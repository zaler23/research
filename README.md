# research

[![Verify Lean 4.36.0](https://github.com/zaler23/research/actions/workflows/verify.yml/badge.svg)](https://github.com/zaler23/research/actions/workflows/verify.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](shelah-nip/lean-toolchain)
[![Code License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Paper License: CC-BY-4.0](https://img.shields.io/badge/Paper-CC--BY--4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

Author: `z`

Research notes, manuscripts, and formalizations organized by topic.

## Projects

- [`shelah-nip/`](shelah-nip/): *Definable Henselian Valuations on Positive-Characteristic NIP Fields* — mathematical proof (using standard Galois, Kummer, and valuation theory) and complete Lean 4.36.0 / Mathlib v4.36.0 formalization of Theorems 1.1–1.2 (`D2.shelah_positive` and `D2.definable_valuation_henselian`, zero external mathematical theorem hypotheses, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only). At the manuscript level, **Corollary 1.3** combines Theorem 1.1 with Jahnke (2024) and Anscombe–Jahnke (2024) to obtain the canonical complete-theory classification $(K, v_K) \models T^{\mathrm{sd}}_e(\widetilde{\mathbb{F}}_p, \Gamma)$ for every infinite non-separably-closed positive-characteristic NIP field (without introducing any external axioms into the Lean formalization).

## Licensing

- **Code and verification scripts** (`shelah-nip/lean/`, `lakefile.toml`, CI workflows): licensed under the [Apache License 2.0](LICENSE) (`Apache-2.0`), aligned with the Lean 4 / Mathlib4 ecosystem.
- **Manuscript** (`shelah-nip/paper/`): licensed under [Creative Commons Attribution 4.0 International (`CC-BY-4.0`)](https://creativecommons.org/licenses/by/4.0/).
