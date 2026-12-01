# Lean verification

## Run from a fresh checkout

Install Git, Python 3.9+, and [Elan](https://github.com/leanprover/elan). The first run needs network access to fetch Lean, Mathlib, and the Mathlib build cache. From the repository root, run the following commands.

```sh
lake --version
lake exe cache get
python3 verify.py
```

[`lean-toolchain`](lean-toolchain) selects Lean 4.32.0. [`lake-manifest.json`](lake-manifest.json) pins Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. Keep the tracked files as checked out when running the verification. The script validates their hashes against [`SHA256SUMS`](SHA256SUMS).

## What the script checks

[`verify.py`](verify.py) builds both Lean libraries, runs the checks in [`checks/`](checks/), and uses `leanchecker` to replay seven modules. It checks the dependencies of selected declarations and their axiom reports. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. One test deliberately omits a local-solvability input and checks that Lean rejects that application. A successful full run exits with status 0 and prints:

```text
Verification passed under the stated assumptions.
```

## What the main Lean theorems assume

The formal counterparts of Theorem 3.1 and the refutation in Section 8 take four analysis results as theorem arguments. An axiom report records which Lean axioms those proofs use. The theorem signatures specify the analysis results supplied as inputs.

| Input | What it supplies |
| --- | --- |
| [`CitedSobolevLocalTheory`](V10/Sobolev69Local.lean#L38) | Sobolev local existence, uniqueness, and a uniform restart time |
| [`CitedUniformSobolevEmbedding`](V10/Sobolev69Local.lean#L64) | A one-dimensional uniform Sobolev embedding estimate |
| [`CitedSobolevEnergyTools`](V10/Sobolev69StandardInputs.lean#L31) | Slab existence and analytic tools for weak differentiation, convolution, multipliers, and energy estimates |
| [`QuotedEmbeddingH3`](V10/Quoted69Embedding.lean#L35) | One-dimensional embeddings used at the `H³` and `H²` levels |

The companion regularity result [`V10.PaperRoute.packed_regularities_from_citations`](V10/Quoted69Final.lean#L21) takes `QuotedEmbeddingOrder` in place of `QuotedEmbeddingH3`.

## Verification record

| Environment | Result |
| --- | --- |
| Lean 4.32.0 and the Mathlib revision above | Clean checkout run of the original `verify.py` pending |
| Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` | Compatibility audit on 2026-11-23. The proof sources built, 65 dependency checks and 88 axiom checks passed, the negative control was rejected as expected, and all seven module replays passed. The audit used the alternate Mathlib manifest and ran the checks separately because the original script enforces Lean 4.32.0. |
