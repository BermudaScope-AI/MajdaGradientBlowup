# Finite-time gradient blow-up with trapped state

**Bermuda Scope**

[Paper (PDF)](paper/paper.pdf) · [Verification guide](VERIFICATION.md)

**Bermuda Scope answered a question that Daqian Li left open in 2009, nearly two decades ago.** Li, a mathematician specializing in partial differential equations and a member of the Chinese Academy of Sciences, asked whether a uniform bound on the solution of a one-dimensional linearly degenerate system also controls its spatial gradient up to a fixed finite time. Such an estimate would provide a route to proving global regularity. Bermuda Scope constructed and proved a counterexample in which the solution stays bounded while its spatial gradient becomes unbounded, even though all characteristic speeds are constant. The result rules out this estimate for arbitrary bounded `C¹` initial data. [Li (2009), §4, equations (4.14)–(4.15)](https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-3-09/2009-03-11.pdf) · [Chinese Academy of Sciences profile](https://casad.cas.cn/ysxx2022/ysmd/sxwl/200906/t20090624_1792045.html)

Li proposed the estimate in connection with Andrew Majda's 1984 conjecture on global smooth solutions for totally linearly degenerate systems. Majda's original formulation assumes uniformly local Sobolev regularity of the initial data. The counterexample uses a bounded `C¹` initial datum outside that class. It settles Li's question in the bounded `C¹` setting and leaves the original Sobolev formulation unresolved. [Majda (1984), p. 89](https://link.springer.com/book/10.1007/978-1-4612-1116-7) · [Paper, §3](paper/paper.pdf)

## What Bermuda Scope did

The Bermuda Scope research system searched for and constructed the counterexample and carried out all the mathematical derivations and proofs underlying the paper's main results. The system first constructed a single wave packet capable of amplifying the spatial gradient. It then rescaled and combined a sequence of wave packets in space to form a single fixed initial datum. The system proved that the corresponding solution takes values in one fixed compact set throughout its evolution, while the supremum of the magnitude of its spatial gradient tends to infinity as time approaches a finite endpoint. This refutes the one-dimensional gradient estimate in Daqian Li's paper. Team collaborators interacted with the system to specify the estimate to be tested and provided feedback on the research direction.

## Check the main results in Lean

| Paper result | Lean declaration |
| --- | --- |
| Theorem 3.1 — existence of the counterexample | [`V10.printed_theorem31_from_citations`](V10/Quoted69Adapter.lean#L81) |
| Section 8 — failure of Li's estimate for these data | [`V10.li_estimate_false_from_citations`](V10/Quoted69Final.lean#L12) |

Both declarations take four explicit analysis results as inputs. The [verification guide](VERIFICATION.md) lists those inputs and explains what the checks establish.

## Run the verification

Install Git, Python 3.9+, and [Elan](https://github.com/leanprover/elan). From the repository root, run the commands below. The project pins Lean 4.32.0 and an exact Mathlib commit.

```sh
lake --version
lake exe cache get
python3 verify.py
```

A successful run ends with `Verification passed under the stated assumptions.` A compatibility run with Lean 4.33.1 passed using a different Mathlib revision. A clean run of the original script with the pinned versions is pending. [Verification record](VERIFICATION.md#verification-record)

## Repository layout

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | Manuscript PDF |
| [`MajdaLi/`](MajdaLi/) and [`V10/`](V10/) | Lean definitions and proofs, imported through [`MajdaLi.lean`](MajdaLi.lean) and [`V10.lean`](V10.lean) |
| [`checks/`](checks/) and [`verify.py`](verify.py) | Verification script and targeted Lean checks |
| [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Lean and Mathlib version pins and build configuration |
| [`SHA256SUMS`](SHA256SUMS) | File checksums used by the verification script |
