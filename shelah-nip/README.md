# Definable Henselian Valuations on Positive-Characteristic NIP Fields

Author: `z`

A proof (using standard Galois, Kummer, and valuation theory) and complete Lean 4.36.0 / Mathlib v4.36.0 formalization of the positive-characteristic branch of Shelah's conjecture on NIP fields, with no external mathematical theorem hypotheses in the verified Lean main theorem.

## Main Theorem

Let $K$ be an infinite field of characteristic $p > 0$ whose first-order theory in the pure language of rings is NIP. If $K$ is not separably closed, then $K$ admits a nontrivial Henselian valuation whose valuation ring is definable in the pure language of rings using finitely many parameters from $K$.

In Lean (`lean/Shelah.lean`):

```lean
def D2.RingNIP.{u_1} : (L : Type u_1) → [CommRing L] → Prop :=
fun L [CommRing L] =>
  ∀ (r s : Type) [Finite r] [Finite s] (X : Set (r ⊕ s → L)),
    Set.univ.Definable ring X →
    ∃ k, 2 ≤ k ∧ ¬∃ y u, ∀ (S : Set (Fin k)) (i : Fin k), Sum.elim (u S) (y i) ∈ X ↔ i ∈ S

theorem D2.shelah_positive.{u} {K : Type u} [Field K] {p : ℕ} [Fact (Nat.Prime p)]
    [CharP K p] [Infinite K] (h : D2.RingNIP K) (hns : ¬IsSepClosed K) :
    ∃ V : ValuationSubring K,
      V.valuation.IsNontrivial ∧ HenselianLocalRing ↥V ∧
      ∃ S : Finset K, (S : Set K).Definable₁ ring ↑V
```

- **Zero external theorem premises**: neither Kaplan–Scanlon–Wagner nor Johnson's Henselianity theorem is assumed as a hypothesis.
- **Standard axioms only**: `#print axioms D2.shelah_positive` and `#print axioms D2.definable_valuation_henselian` depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, and zero `native_decide`.
- **Exact scope**: applies directly to the positive-characteristic infinite NIP field $K$ itself, without assuming finite dp-rank, perfection, saturation, finite index of power cosets, or an ambient definable topology. It does not address characteristic zero.

### Manuscript-Level Classification Corollary (Corollary 1.3)

Combining Theorem 1.1 (`D2.shelah_positive`) with the equicharacteristic-$p$ NIP transfer and classification theorems of Jahnke (2024) and Anscombe–Jahnke (2024), **Corollary 1.3** in `paper/main.tex` characterizes the canonical Henselian valuation $v_K$ of every infinite non-separably-closed positive-characteristic NIP field $K$: $v_K$ is nontrivial with algebraically closed residue field $k \models \mathrm{ACF}_p$ and $p$-divisible value group $\Gamma = v_K K$, $(K, v_K)$ is a separably defectless (equivalently, separably algebraically maximal) Kaplansky valued field, and in the valued-field language $\mathcal{L}_{\mathrm{val}}$ its complete theory is $T^{\mathrm{sd}}_e(\widetilde{\mathbb{F}}_p, \Gamma)$ (where $[K : K^p] = p^e$, $e \in \mathbb{N} \cup \{\infty\}$; in the perfect case $e = 0$, $(K, v_K) \equiv (\widetilde{\mathbb{F}}_p((\Gamma)), v_\Gamma)$).

- **Verification boundary**: Theorems 1.1 and 1.2 are formally verified in Lean 4.36.0 with zero external axioms (`[propext, Classical.choice, Quot.sound]`). Corollary 1.3 relies on the cited external literature (Jahnke 2024, Anscombe–Jahnke 2024, Jahnke–Simon 2020, Jahnke–Koenigsmann 2015, Kuhlmann 2016, Delon 1982) and is therefore stated solely in the manuscript so that the 32 Lean modules remain completely axiom-free.

## Repository Contents

- `paper/main.tex` and `paper/main.pdf`: Paper presenting the main proof in Sections 1–7, supporting proofs for Artin–Schreier locality and direct Henselianity in Appendices A–B, and a complete 32-module Lean interface map in Appendix C.
- `lean/`: The 32 frozen Lean 4.36.0 source modules, `check.sh`, and `direct.sha256` integrity manifest.
- `lean-toolchain` and `lakefile.toml`: Pinned Lean `v4.36.0` and Mathlib `v4.36.0` configuration for clean-room reproduction.

## Verification and Reproduction

Requires Lean 4.36.0 (`elan`) and Mathlib `v4.36.0`.

### 1. Verify SHA-256 Integrity of the 32 Frozen Lean Modules

```sh
(cd lean && shasum -a 256 -c direct.sha256)
```

### 2. Fetch Prebuilt Mathlib v4.36.0 Cache and Build via Lake

```sh
lake update
lake exe cache get
lake build Shelah
```

### 3. Clean-Room Module-by-Module Compilation and Kernel Replay

Using the Mathlib environment supplied by `lake env`, compile all 32 modules into an isolated temporary directory and optionally replay every module through `leanchecker`:

```sh
lake env sh lean/check.sh
REPLAY=1 lake env sh lean/check.sh
```

A successful run ends with:

```text
'D2.definable_valuation_henselian' depends on axioms: [propext, Classical.choice, Quot.sound]
'D2.shelah_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS D2.shelah_positive
```

### 4. Recompile the Paper PDF

```sh
tectonic paper/main.tex
```

## Module Overview

The 32 Lean modules in `lean/` (verified in topological order by `lean/check.sh`) organize into five layers:

1. **Averaging, Majority Colors, and Bounded Breadth**: `Base.lean`, `Means.lean`, `Majority.lean`, `Kummer.lean`, `TraceAlgebra.lean`, `TraceHit.lean`, `AffineSampling.lean`, `AffineMoments.lean`, `AffineCollision.lean`, `Affine.lean`, `Breadth.lean`.
2. **Stabilizer Ring, Lagrange Splitting, and Definability**: `RingBuild.lean`, `Combine.lean`, `Constants.lean`, `DefinLogic.lean`, `DefinSemantics.lean`, `Definable.lean`, `Descent.lean`.
3. **Galois–Kummer Entrance and Artin–Schreier Locality**: `EntranceAS.lean`, `EntranceConstants.lean`, `Entrance.lean`, `Patterns.lean`, `Interpolate.lean`, `ASLocal.lean`, `DirectCore.lean`.
4. **Coordinate Interpretation and Direct Henselianity**: `Transfer.lean`, `CoordinatesAS.lean`, `HenselFinite.lean`, `HenselSplit.lean`, `HenselNormal.lean`, `Hensel.lean`.
5. **Main Theorem**: `Shelah.lean` (`D2.definable_valuation_henselian`, `D2.shelah_positive`).

## Prior Work Attribution

Key algebraic and model-theoretic ingredients build on Kaplan–Scanlon–Wagner (2011, arXiv:1009.5421), Dupont–Hasson–Kuhlmann (2017, arXiv:1704.02910), Johnson (2019–2026, arXiv:1903.11322, 1910.05932, 2004.14732, 2005.13989, 2111.02095, 2201.02778, 2504.10927, ICM 2026), Bays / Chernikov–Hempel (2019, arXiv:1912.02385v3), Boissonneau (2021, arXiv:2108.12678v2), and Conant–Freitag–Terry–Ye (2026, arXiv:2611.31356v2). The manuscript-level classification corollary (Corollary 1.3) additionally invokes Engler–Prestel (2005), Jahnke–Koenigsmann (2015), Simon (2015), Kuhlmann (2016), Jahnke–Simon (2020), Jahnke (2024, J. Math. Log. 24, no. 2, 2350006), Anscombe–Jahnke (2024, J. Lond. Math. Soc. 109, no. 3, e12868), and Delon (1982). In particular, the Artin–Schreier quotient interpolation in `Interpolate.lean` is an elementary corollary of Moore matrix invertibility and is not claimed as a new algebraic lemma. Full references appear in `paper/main.tex`.

## Licensing

- **Lean 4.36.0 formalization and scripts** (`lean/`, `lakefile.toml`, `lean-toolchain`): [Apache License 2.0](../LICENSE) (`Apache-2.0`).
- **Manuscript** (`paper/main.tex`, `paper/main.pdf`): [Creative Commons Attribution 4.0 International (`CC-BY-4.0`)](https://creativecommons.org/licenses/by/4.0/).
