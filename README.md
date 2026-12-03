# Counterexample to a 1D hyperbolic gradient estimate related to Majda’s conjecture

[简体中文](README_zh.md) · [Paper (PDF)](paper/paper.pdf) · [Verification guide](VERIFICATION.md)

In this repository, mathematicians used BermudaScope to study a gradient estimate for solutions of one-dimensional hyperbolic conservation laws related to Majda’s conjecture. They constructed and proved a counterexample, giving a negative answer to a question that had remained open for nearly two decades. The repository also includes a Lean 4 formalization.

## 🌟 What is BermudaScope?

**BermudaScope** is an AI system built to support the full research process. **Researchers steer exploration. Models carry out verification.**

- 🧭 **Researcher-led exploration.** Researchers use their insight and creativity to choose questions and guide the direction of inquiry.
- 🌳 **Transparent reasoning and ongoing correction.** A multi-agent system and in-house specialized models derive, verify, and revise results on a visible reasoning tree.
- 🔬 **Cross-disciplinary research support.** Supports complex tasks across foundational theory, computational science, and the natural sciences.

## 📌 Counterexample to a one-dimensional gradient estimate

A 2009 paper discussing Andrew Majda’s 1984 conjecture on global smooth solutions for totally linearly degenerate systems posed a related gradient estimate question: does a uniform bound on the solution also control its spatial gradient up to a fixed finite time? Such an estimate would provide a route to proving global regularity. The question remained open for nearly two decades. In this work, mathematicians used BermudaScope to construct and prove a counterexample. Even when all characteristic speeds are constant, the solution can stay in a fixed compact set while its spatial gradient becomes unbounded in finite time. The result rules out this estimate for arbitrary bounded `C¹` initial data. [2009 paper, §4, equations (4.14)–(4.15)](https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-3-09/2009-03-11.pdf#page=8)

Majda’s original formulation assumes uniformly local Sobolev regularity of the initial data. The counterexample uses a bounded `C¹` initial datum outside that class. It gives a negative answer to the gradient estimate problem in the bounded `C¹` setting while leaving Majda’s original Sobolev formulation unresolved. [Majda (1984), p. 89](https://link.springer.com/book/10.1007/978-1-4612-1116-7) · [Paper, §3](paper/paper.pdf)

## 🔬 What BermudaScope did

The researchers specified the estimate to test and provided feedback during the investigation. BermudaScope searched for and constructed the counterexample and carried out all the mathematical derivations and proofs underlying the paper's main results. The system first constructed a single wave packet capable of amplifying the spatial gradient. It then rescaled and combined a sequence of wave packets in space to form a single fixed initial datum. The system proved that the corresponding solution takes values in one fixed compact set throughout its evolution, while the supremum of the magnitude of its spatial gradient tends to infinity as time approaches a finite endpoint. This refutes the one-dimensional gradient estimate for linearly degenerate hyperbolic conservation laws with bounded `C¹` initial data.

## 🧩 Check the main results in Lean

Use `import MajdaGradientBlowup` to load the definitions and proofs.

| Paper result | Lean declaration |
| --- | --- |
| Theorem 3.1 — existence of the counterexample | [`MajdaGradientBlowup.Proofs.printed_theorem31_from_citations`](MajdaGradientBlowup/Proofs/Quoted69Adapter.lean#L81) |
| Section 8 — failure of the bounded-state gradient estimate for these data | [`MajdaGradientBlowup.Proofs.gradient_estimate_false_from_citations`](MajdaGradientBlowup/Proofs/Quoted69Final.lean#L12) |

Both declarations take four explicit analysis results as inputs. The [verification guide](VERIFICATION.md) lists those inputs and explains what the checks establish.

## ⚡ Run the verification

Install Git, Python 3.9+, and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
lake --version
lake exe cache get
python3 verify.py
```

The full verification suite passed with Lean 4.32.0. [Verification record](VERIFICATION.md#verification-record)

## 🌳 Repository layout

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | Manuscript PDF |
| [`MajdaGradientBlowup.lean`](MajdaGradientBlowup.lean) | Public entry point for the Lean library |
| [`MajdaGradientBlowup/`](MajdaGradientBlowup/) | Foundational definitions, counterexample construction, and the formal statement of the paper's bounded `C¹` claim |
| [`MajdaGradientBlowup/Proofs/`](MajdaGradientBlowup/Proofs/) | Wave-packet estimates, assembly of the fixed initial datum, and the proofs corresponding to the paper's main results |
| [`checks/`](checks/) and [`verify.py`](verify.py) | Verification script and targeted Lean checks |
| [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Lean and Mathlib version pins and build configuration |
| [`SHA256SUMS`](SHA256SUMS) | Checksums for the Lean sources, verification scripts, build configuration, and paper PDF |

## 📄 License

The Lean source files, verification scripts, and build configuration are licensed under [Apache-2.0](LICENSE).
