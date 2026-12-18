# Only the last $O(\log n)$ layers matter

**Polynomial-time classical simulation of random quantum circuit sampling with non-unital noise in 1D and beyond**<br>
Contributed by Antonio Anna Mele · Freie Universität Berlin · December 18, 2026

[Hexagon](https://hexagonmath.org/2612.03973) · [PDF](paper/Logarithmic-Effective-Depth.pdf) · [Proof guide](docs/Proofs.md) · [Inspect the statements](scripts/Statements.lean) · [Reproduce the checks](#verification)

How much of a noisy random quantum circuit do you need to simulate? The paper shows that, for a fixed input, restarting only the final logarithmically many layers suffices to approximate the whole output state. In one dimension those layers can be contracted efficiently.

**Partial Lean 4 formalization.** This repository contains machine-checked proofs of individual results and conditional reductions for all five main theorems. Important circuit-level arguments remain open in Lean. In particular, a successful build does not certify the full manuscript.

## Help with the Lean formalization

If you have an AI coding agent, feel free to point it at this repository and ask it to prove one of the missing lemmas. Even a single lemma would be very helpful!

[Issue #1](https://github.com/AntMele/noisy-rcs/issues/1) has a prompt you can copy and a few suggested tasks. Leave a comment there to coordinate, then fork the repository and work on a branch. Please review your agent’s changes, run `bash scripts/verify.sh` and open a pull request against `main`. If you spot a gap in the paper or a mismatch with the Lean statement, please open an issue.

## Where to start

- [Quantum Pinsker inequality](NoisyRCS/Pinsker.lean) proves $2d_{\rm tr}(\rho,\sigma)^2\leq D(\rho\Vert\sigma)$ from a spectral expansion, including singular states with nested supports.
- [A concrete circuit](NoisyRCS/Product.lean) proves a logarithmic restart bound for an explicit ensemble of independent qubit rotations with amplitude damping. It covers arbitrarily many sites, product inputs and computational-basis measurements.
- [The general trace-distance argument](NoisyRCS/Trace.lean) gives the paper's exponential rate and prefactor from local information inequalities. [The simulation argument](NoisyRCS/Simulation.lean) then accounts for truncation and numerical error separately.

## Status of the main results

| Paper | Checked in Lean | Main missing step |
|---|---|---|
| 1 · Trace distance | [Local deficits to exponential decay](NoisyRCS/Trace.lean) | Derive the entropy data from the random circuit |
| 2 · Sampling in 1D | [Seeded sampling](NoisyRCS/Sampling.lean) and [contraction costs](NoisyRCS/Chain.lean) | Construct the tensors and certify the numerical estimates from the gates |
| 3 · Diamond norm | [Reference systems](NoisyRCS/Reference.lean), [stopping argument](NoisyRCS/Diamond.lean) and [decay from window estimates](NoisyRCS/Uniform.lean) | Establish the window estimate and the full norm identification |
| 4 · Higher dimensions | [Truncated recursion and sampling criterion](NoisyRCS/Lattice.lean) | Prove the circuit moment and counting estimates, thresholds and runtime |
| 5 · Necessity of logarithmic depth | [Amplification and prediction bounds](NoisyRCS/Lower.lean) | Derive the independent marginals and local signal bounds |

The probability spaces in Lean are finite. The [proof guide](docs/Proofs.md) distinguishes hypotheses on individual channels, estimates for random circuits and conclusions proved from them.

## Verification

With [elan](https://github.com/leanprover/elan), Bash and Python 3 installed, run the following command from the repository root.

```bash
bash scripts/verify.sh
```

This fetches the required Mathlib cache, checks the PDF digest and module list, builds the project with warnings treated as failures, and audits transitive axiom dependencies. After the first run, use `bash scripts/verify.sh --cached`. To print the exact hypotheses and conclusions, run `lake env lean scripts/Statements.lean`.

Lean 4.22.0 and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The [audit](scripts/Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. Mathematical hypotheses appear in theorem types and remain essential even when the axiom audit passes.

## Provenance

The [PDF](paper/Logarithmic-Effective-Depth.pdf) is the author copy of the manuscript published as **Hexagon 2612.03973v1**, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The manuscript describes the role of AI on its first page. AI agents also developed this Lean formalization. The paper's license applies to the PDF.
