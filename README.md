# Response-Dependent Local Regression

**Gérard Biau and Xavier Fresquet**

This repository contains the manuscript and Lean 4 artifact for
*Response-Dependent Local Regression: Complexity Budgets and a Consistent CART
Model*.

The paper proves a finite-family entropy bound for response-dependent local
averaging and a consistency theorem for an explicitly response-dependent
recursive midpoint-CART estimator on a balanced dyadic design. Under an
additive linear signal, bounded Rademacher noise, quantitative non-resonance,
and depth

```text
D_M = floor(c log_2 n_M),    c(p + 4) < p,    cp <= 1,
```

the risk of the actual learned tree and the quantity entering condition H2.1
of Scornet, Biau, and Vert both tend to zero. The manuscript also derives exact
cap and Kish response-selection phase diagrams and fixed-distribution
nearest-neighbour counterexamples.

The CART theorem is deliberately scoped: it concerns the complete fixed
dyadic design and midpoint-only balanced splits, not unrestricted
empirical-threshold CART or Breiman forests.

## Contents

- `paper/main.tex` — manuscript source.
- `paper/references.bib` — bibliography.
- `paper/adaptive-weighted-regression.pdf` — compiled manuscript.
- `BRTC.lean` and `BRTC/` — Lean source tree.
- `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` — pinned build
  environment.

## Reproduce the formal checks

With Lake and the pinned Lean toolchain installed:

```sh
lake build BRTC
rg -n '^\s*(axiom|opaque)\b|\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|implemented_by' BRTC BRTC.lean
```

The second command should return only explanatory prose that states the audit
policy. Public theorem files also contain `#print axioms` commands. The reported
declarations depend only on Mathlib's standard logical axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Build the paper

From `paper/`:

```sh
tectonic main.tex
```

or use a standard `latexmk` installation. The two source files can also be
uploaded directly to Overleaf.

## Verification boundary

The Lean development proves the finite-dimensional implications from their
explicit hypotheses. It includes the strict global good event, the common
noise contribution to expected balanced CART scores, learned-tree/population-
tree identification, the learned-risk bound, and the H2.1 limit. Gaussian
Poincaré, the strong law for L-statistics, and the conditional-i.i.d.
identification in the nearest-neighbour embedding remain analytic or literature
inputs, as stated in the manuscript.

The development was produced interactively with Aristotle and audited by
clean builds, forbidden-token scans, and declaration-level axiom reports. The
Lean kernel, rather than model-generated prose, is the source of proof
verification.
