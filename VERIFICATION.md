# Lean verification

## Run from a fresh checkout

Install Git, Python 3.9+, and [Elan](https://github.com/leanprover/elan). The first run needs network access to fetch Lean, Mathlib, and the Mathlib build cache. From the repository root, run the following commands.

```sh
lake --version
lake exe cache get
python3 verify.py
```

[`lean-toolchain`](lean-toolchain) selects Lean 4.32.0. [`lake-manifest.json`](lake-manifest.json) pins Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. The first run downloads the Mathlib cache and builds the `MajdaGradientBlowup` library. Later runs can reuse those build artifacts.

## What the script checks

[`verify.py`](verify.py) builds the `MajdaGradientBlowup` library, runs the checks in [`checks/`](checks/), and uses `leanchecker` to replay seven proof modules. It checks the dependencies of selected declarations and their axiom reports. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. One test deliberately omits a local-solvability input and checks that Lean rejects that application. A successful full run exits with status 0 and prints:

```text
Verification passed under the stated assumptions.
```

The script checks [`SHA256SUMS`](SHA256SUMS) before and after verification. The manifest covers `MajdaGradientBlowup.lean`, all Lean files in `MajdaGradientBlowup/` and `checks/`, the three build configuration files, `verify.py`, and the paper PDF. Regenerate the manifest from the Git-normalized files when any of these inputs change.

## What the main Lean theorems assume

The formal counterparts of Theorem 3.1 and the refutation in Section 8 take four analysis results as theorem arguments. An axiom report records which Lean axioms those proofs use. The theorem signatures specify the analysis results supplied as inputs.

| Input | What it supplies |
| --- | --- |
| [`CitedSobolevLocalTheory`](MajdaGradientBlowup/Proofs/Sobolev69Local.lean#L38) | Sobolev local existence, uniqueness, and a uniform restart time |
| [`CitedUniformSobolevEmbedding`](MajdaGradientBlowup/Proofs/Sobolev69Local.lean#L64) | A one-dimensional uniform Sobolev embedding estimate |
| [`CitedSobolevEnergyTools`](MajdaGradientBlowup/Proofs/Sobolev69StandardInputs.lean#L31) | Slab existence and analytic tools for weak differentiation, convolution, multipliers, and energy estimates |
| [`QuotedEmbeddingH3`](MajdaGradientBlowup/Proofs/Quoted69Embedding.lean#L35) | One-dimensional embeddings used at the `H³` and `H²` levels |

The companion regularity result [`MajdaGradientBlowup.Proofs.PaperRoute.packed_regularities_from_citations`](MajdaGradientBlowup/Proofs/Quoted69Final.lean#L21) takes [`QuotedEmbeddingOrder`](MajdaGradientBlowup/Proofs/Quoted69JetEmbedding.lean#L74) in place of `QuotedEmbeddingH3`.

## Verification record

The full verification suite passed with Lean 4.32.0. It checked dependencies, axioms and theorem signatures, obtained the expected rejection in the negative test, and replayed all seven proof modules.
