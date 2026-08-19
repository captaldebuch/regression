# Adaptive Weighted Regression

**Gérard Biau and Xavier Fresquet**

This repository contains the review manuscript and reproducibility files for
*Adaptive Weighted Regression: Local Complexity, Noise Tails, and Effective
Sample Size*.

The paper studies local averaging rules whose weights may depend on the full
labelled sample. Its positive result separates the geometric requirement of
cell shrinkage from the stochastic cost of response-adaptive selection. For a
finite feature-measurable family of candidate cells, minimum leaf size
`k_n`, and depth `d_n`, the adaptive noise contribution vanishes under

```text
k_n -> infinity,       d_n log(n p_n) / k_n -> 0.
```

Together with selected-cell shrinkage and continuity of the regression
function at the query, this yields pointwise L2 consistency. The manuscript
also gives finite-sample adversaries and asymptotic counterexamples showing
why nominal effective sample size alone does not control response-adaptive
selection. It does **not** claim to prove cell shrinkage for greedy CART.

## Files

- [`paper/main.tex`](paper/main.tex) — LaTeX manuscript source.
- [`paper/references.bib`](paper/references.bib) — complete bibliography used
  by the manuscript.
- [`paper/adaptive-weighted-regression.pdf`](paper/adaptive-weighted-regression.pdf)
  — compiled review manuscript.

## Build

From the repository root, either run

```sh
mkdir -p build
tectonic paper/main.tex --outdir build
```

or use a standard `latexmk` installation:

```sh
mkdir -p build
latexmk -pdf -output-directory=build paper/main.tex
```

The source can also be uploaded directly to Overleaf together with
`references.bib`.

## Formal verification and disclosure

The manuscript identifies precisely which finite-dimensional algebra,
probability bounds, consistency implications, and asymptotic counterexamples
were checked in Lean 4. The shrinking-cell bias theorem and the assembled L2
consistency implication were independently kernel-checked through
[Aristotle](https://aristotle.harmonic.fun/dashboard/requests/ae6f10a0-4e7c-4453-9389-8c2402625625?task=becf5c91-347a-426b-8723-7aca36566ccf).
The mathematical scope and limitations of that verification are stated in the
paper's final sections; machine checking is not presented as evidence of
novelty or as a substitute for statistical assumptions.

## Status

Review draft dated August 19, 2026. The current manuscript proves the full
bias-plus-noise consistency result under an explicit shrinkage hypothesis.
A matching lower bound for the recursive-partition leaf-size threshold remains
open and is not claimed.
