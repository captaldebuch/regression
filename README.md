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
also derives exact cap and Kish phase diagrams, constructs explicit symmetric
selectors attaining them under one fixed Bernoulli distribution, and embeds
the resulting positive-risk limits into pointwise and integrated nearest-
neighbour regression. It does **not** claim to prove cell shrinkage for greedy
CART or a sharp converse for the recursive-partition leaf-size budget.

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
were checked in Lean 4. The latest [Aristotle
audit](https://aristotle.harmonic.fun/dashboard/requests/ae6f10a0-4e7c-4453-9389-8c2402625625?task=4ae96677-6d04-4d55-9b10-737b3e23dd3f)
checks the explicit symmetric phase-diagram selectors, the geometric and
binomial nearest-neighbour ingredients, the good-event integration bridges,
and the deterministic core of the arbitrary-Gaussian-selector bound. Gaussian
Poincare and Gaussian moment identities, as well as the conditional-i.i.d.
nearest-neighbour identification, remain explicit analytic hypotheses in the
Lean assembly.
The mathematical scope and limitations of that verification are stated in the
paper's final sections; machine checking is not presented as evidence of
novelty or as a substitute for statistical assumptions.

## Status

Final-review draft dated August 19, 2026. The current manuscript proves the
full bias-plus-noise consistency result under an explicit shrinkage hypothesis
and gives exact fixed-distribution symmetric inconsistency phase diagrams. A
matching lower bound for the recursive-partition leaf-size threshold remains
open and is not claimed.
