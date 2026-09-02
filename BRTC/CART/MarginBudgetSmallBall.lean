import Mathlib
import BRTC.CART.MassWeightedMargin

/-!
# Task 5: can the mass-weighted margin budget be bounded analytically?

This module investigates — **without assuming any of it** — the route

  Gaussian responses  →  degree-two small-ball estimate  →  per-node margin
  failure probability  →  mass-weighted budget  →  H2.1 rate.

Conditionally on the covariates and on the current node, the CART empirical
score of a candidate split is a quadratic form in the response vector, so the
difference `L_s − L_t` of two candidate scores is a degree-two polynomial in a
Gaussian vector.  A Carbery–Wright-type inequality would then bound
`P(|L_s − L_t| ≤ ε)` by `C √(ε/v)` under a nondegeneracy hypothesis
`‖L_s − L_t‖_{L²} ≥ v`.

## What is in Lean here

* `CarberyWrightDegreeTwo` — the analytic input, stated as a **named
  proposition** (a `def … : Prop`), never as an axiom and never assumed by any
  theorem except as an explicit hypothesis.  It is the only
  `ASSUMED_ANALYTIC_INPUT` of the development.
* `prob_exists_le_sum_over_pairs` — the union over candidate split pairs
  (proved).
* `expected_marginBudget_le_of_mass_bounds` — the mass weights are retained
  before summing over the nodes: `E[R] ≤ Σ_v w_v P(bad_v)` where `w_v` is a
  deterministic upper bound on the cell mass `μ_X(A_v)` (proved).
* `expected_marginBudget_le_uniform` — with `Σ_v w_v ≤ D` (one unit of mass per
  level, `D` levels, or any balance/minimum-child-size condition producing a
  summable weight family) and a uniform per-node bound `b`, `E[R] ≤ D b`
  (proved).
* `rate_of_sqrt_budget` — a budget of size `K √θ_n` satisfies the H2.1 rate
  condition exactly when `L_n K² θ_n → 0` (proved).

## Findings (see the report for the discussion)

* **Atoms.**  Ties and identical candidate partitions do create atoms at zero:
  `BRTC.CART.duplicate_split_forces_marginFail` shows `P(bad_v) = 1` in that
  case, so *some* nondegeneracy hypothesis is unavoidable and no unconditional
  density bound exists.
* **Necessary nondegeneracy.**  What is needed is a lower bound on the `L²`
  norm of the *difference* of the two score functionals, uniformly over the
  candidate pairs actually compared at a node — not a density bound on the
  response noise.
* **Rate.**  The small-ball route gives `P(bad_v) ≲ Q² C √(η/v)` with
  `η = 12B²/N` the certified score wobble, hence a budget of order
  `D Q² C B / √(N v)`, i.e. `r_n = O(√(1/N_n))` up to the pair count.  This is
  strong enough for H2.1 only if `(log a_n)^{2p−2} (log n)² D_n² Q_n⁴ B²/(N_n v)
  → 0`, which needs a *count* on the candidate pairs — see
  `BRTC.CART.union_bound_over_splits_needs_a_count`.
* **Grid / minimum child size.**  A finite threshold grid (or a minimum child
  size) is needed twice: to make `Q` finite in the union bound, and to keep the
  nondegeneracy constant `v` bounded away from `0`, since splits isolating one
  observation make the two score functionals nearly identical.
-/

namespace BRTC.CART

open MeasureTheory ProbabilityTheory Filter Topology

section AnalyticInput

/-- A degree-two polynomial in the vector `x`. -/
def quadraticPoly (m : ℕ) (c : ℝ) (b : Fin m → ℝ) (A : Fin m → Fin m → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  c + (∑ i, b i * x i) + ∑ i, ∑ j, A i j * (x i * x j)

/-- **The analytic input (paper-level, not formalized).**

`CarberyWrightDegreeTwo Ccw` says: for a standard Gaussian vector, every
degree-two polynomial `Q` whose `L²` norm is at least `v > 0` satisfies the
small-ball bound

  `P(|Q| ≤ ε) ≤ Ccw · √(ε / v)`.

This is a Carbery–Wright-type statement.  It is **not** proved here and **not**
an axiom: it is a named proposition, and every theorem that uses it takes it as
an explicit hypothesis. -/
def CarberyWrightDegreeTwo (Ccw : ℝ) : Prop :=
  ∀ (m : ℕ) (c : ℝ) (b : Fin m → ℝ) (A : Fin m → Fin m → ℝ) (v ε : ℝ),
    0 < v → 0 ≤ ε →
    v ^ 2 ≤ ∫ x, (quadraticPoly m c b A x) ^ 2
      ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1)) →
    ((Measure.pi (fun _ : Fin m => gaussianReal 0 1))
        {x | |quadraticPoly m c b A x| ≤ ε}).toReal
      ≤ Ccw * Real.sqrt (ε / v)

end AnalyticInput

section UnionOverPairs

variable {Ω ι : Type*} [Fintype Ω]

open scoped Classical in
/-- **Union over candidate split pairs.**  The probability that *some* pair of
candidate splits is `ε`-close is at most the sum of the pairwise small-ball
probabilities.  Proved; the point of
`BRTC.CART.union_bound_over_splits_needs_a_count` is that this is useful only
when the number of pairs is controlled. -/
theorem prob_exists_le_sum_over_pairs
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (S : Finset ι) (E : ι → Ω → Prop) :
    (∑ ω, p ω * if ∃ i ∈ S, E i ω then (1:ℝ) else 0)
      ≤ ∑ i ∈ S, ∑ ω, p ω * (if E i ω then (1:ℝ) else 0) := by
  classical
  have hpt : ∀ ω, (p ω * if ∃ i ∈ S, E i ω then (1:ℝ) else 0)
      ≤ ∑ i ∈ S, p ω * (if E i ω then (1:ℝ) else 0) := by
    intro ω
    by_cases hex : ∃ i ∈ S, E i ω
    · obtain ⟨i, hiS, hi⟩ := hex
      have hex' : ∃ i ∈ S, E i ω := ⟨i, hiS, hi⟩
      have hsingle : p ω * (if ∃ i ∈ S, E i ω then (1:ℝ) else 0)
          ≤ p ω * (if E i ω then (1:ℝ) else 0) := by
        simp [hi, hex']
      refine hsingle.trans ?_
      refine Finset.single_le_sum (f := fun i => p ω * (if E i ω then (1:ℝ) else 0)) ?_ hiS
      intro w _
      by_cases hw : E w ω <;> simp [hw, hp ω]
    · have h0 : (p ω * if ∃ i ∈ S, E i ω then (1:ℝ) else 0) = 0 := by simp [hex]
      rw [h0]
      refine Finset.sum_nonneg fun w _ => ?_
      by_cases hw : E w ω <;> simp [hw, hp ω]
  calc (∑ ω, p ω * if ∃ i ∈ S, E i ω then (1:ℝ) else 0)
      ≤ ∑ ω, ∑ i ∈ S, p ω * (if E i ω then (1:ℝ) else 0) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ i ∈ S, ∑ ω, p ω * (if E i ω then (1:ℝ) else 0) := Finset.sum_comm

end UnionOverPairs

section BudgetExpectation

variable {Ω node : Type*} [Fintype Ω]

open scoped Classical in
/-- **Retaining the cell-mass weights before summing over the nodes.**

If the cell mass of node `v` is at most the deterministic weight `w v` and the
margin-failure probability at `v` is at most `b v`, then

  `E[R] = E[Σ_v mass_v 1{bad_v}] ≤ Σ_v w v · b v`.

This is a mass-weighted finite union bound: the weights stay inside the sum,
although their total may still grow with the number of levels. -/
theorem expected_marginBudget_le_of_mass_bounds
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (V : Finset node) (mass : Ω → node → ℝ) (bad : Ω → node → Prop)
    (w b : node → ℝ)
    (hmass : ∀ ω v, 0 ≤ mass ω v) (hub : ∀ ω v, mass ω v ≤ w v)
    (hbad : ∀ v ∈ V, (∑ ω, p ω * if bad ω v then (1:ℝ) else 0) ≤ b v)
    (hw : ∀ v, 0 ≤ w v) :
    (∑ ω, p ω * ∑ v ∈ V, mass ω v * (if bad ω v then (1:ℝ) else 0))
      ≤ ∑ v ∈ V, w v * b v := by
  classical
  have hswap : (∑ ω, p ω * ∑ v ∈ V, mass ω v * (if bad ω v then (1:ℝ) else 0))
      = ∑ v ∈ V, ∑ ω, p ω * (mass ω v * (if bad ω v then (1:ℝ) else 0)) := by
    have h1 : ∀ ω, p ω * (∑ v ∈ V, mass ω v * (if bad ω v then (1:ℝ) else 0))
        = ∑ v ∈ V, p ω * (mass ω v * (if bad ω v then (1:ℝ) else 0)) :=
      fun ω => Finset.mul_sum _ _ _
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun v hv => ?_
  have hstep : ∀ ω, p ω * (mass ω v * (if bad ω v then (1:ℝ) else 0))
      ≤ w v * (p ω * (if bad ω v then (1:ℝ) else 0)) := by
    intro ω
    by_cases hb : bad ω v
    · rw [if_pos hb]
      have h := mul_le_mul_of_nonneg_left (hub ω v) (hp ω)
      simp only [mul_one]
      calc p ω * mass ω v ≤ p ω * w v := h
        _ = w v * p ω := mul_comm _ _
    · simp [hb]
  calc (∑ ω, p ω * (mass ω v * (if bad ω v then (1:ℝ) else 0)))
      ≤ ∑ ω, w v * (p ω * (if bad ω v then (1:ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ => hstep ω
    _ = w v * ∑ ω, p ω * (if bad ω v then (1:ℝ) else 0) := by rw [Finset.mul_sum]
    _ ≤ w v * b v := mul_le_mul_of_nonneg_left (hbad v hv) (hw v)

open scoped Classical in
/-- **Uniform form.**  With a total weight budget `Σ_{v ∈ V} w v ≤ D` (one unit
of mass per level times the number of levels, or any balance / minimum-child
condition) and a uniform per-node margin-failure bound `b`, the expected
mass-weighted margin budget is at most `D · b`. -/
theorem expected_marginBudget_le_uniform
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (V : Finset node) (mass : Ω → node → ℝ) (bad : Ω → node → Prop)
    (w : node → ℝ) (b D : ℝ)
    (hmass : ∀ ω v, 0 ≤ mass ω v) (hub : ∀ ω v, mass ω v ≤ w v)
    (hbad : ∀ v ∈ V, (∑ ω, p ω * if bad ω v then (1:ℝ) else 0) ≤ b)
    (hw : ∀ v, 0 ≤ w v) (hb : 0 ≤ b) (hD : ∑ v ∈ V, w v ≤ D) :
    (∑ ω, p ω * ∑ v ∈ V, mass ω v * (if bad ω v then (1:ℝ) else 0)) ≤ D * b := by
  classical
  have h1 := expected_marginBudget_le_of_mass_bounds p hp V mass bad w (fun _ => b)
    hmass hub hbad hw
  refine h1.trans ?_
  calc (∑ v ∈ V, w v * b) = (∑ v ∈ V, w v) * b := by rw [Finset.sum_mul]
    _ ≤ D * b := mul_le_mul_of_nonneg_right hD hb

end BudgetExpectation

section Rate

/-- **The square-root budget in the H2.1 rate condition.**

If the mass-weighted budget has the small-ball form `r_n = K √θ_n`, then the
H2.1 rate condition `L_n r_n² → 0` is exactly `L_n K² θ_n → 0`.  With
`θ_n = η_n / v = 12 B² /(N_n v)` and `K = D_n Q_n² C`, this is the rate
requirement discussed in the report. -/
theorem rate_of_sqrt_budget (K : ℝ) (theta L : ℕ → ℝ)
    (htheta : ∀ n, 0 ≤ theta n)
    (hlim : Tendsto (fun n => L n * (K ^ 2 * theta n)) atTop (𝓝 0)) :
    Tendsto (fun n => L n * (K * Real.sqrt (theta n)) ^ 2) atTop (𝓝 0) := by
  have hrw : ∀ n, L n * (K * Real.sqrt (theta n)) ^ 2 = L n * (K ^ 2 * theta n) := by
    intro n
    rw [mul_pow, Real.sq_sqrt (htheta n)]
  simpa [hrw] using hlim

end Rate

#print axioms prob_exists_le_sum_over_pairs
#print axioms expected_marginBudget_le_of_mass_bounds
#print axioms expected_marginBudget_le_uniform
#print axioms rate_of_sqrt_budget

end BRTC.CART
