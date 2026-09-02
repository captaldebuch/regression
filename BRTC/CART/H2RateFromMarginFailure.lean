import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import BRTC.CART.MeasureConnectionCoupling
import BRTC.CART.MeasureConnectionConditioning
import BRTC.CART.FinitePairMaximum
import BRTC.CART.MeasurePathUnionBound
import BRTC.CART.PathFailureDecomposition
import BRTC.CART.H2RateAssembly

/-!
# Conditional H2-rate assembly from an assumed margin-failure bound

This module contains the final implication of the chain.  Everything upstream
of the anti-concentration estimate is *assumed*, and this is stated explicitly
in every theorem: the sequence `aSeq n` bounding the probability of a margin
failure somewhere along the path is a hypothesis, **not** something proved
here.

## Spaces

Two probability spaces occur, exactly as in `MeasureConnectionConditioning`:

* `Ω` with measure `μ`: the remaining responses and the tree randomization.
  This is the space over which the connection functional is averaged, and it is
  the space on which the margin-failure events `badMargin v` live: whether a
  margin failure occurs is a property of the data and of the tree
  randomization.
* `α` with measure `κ`: the outer label configuration.  For a single
  connection pair this may be represented by the conditioned response pair.
  To model the maximum over several pairs jointly, `α` must instead contain
  the common label configuration on which every indexed functional is
  evaluated.  This module does not construct the exact SBV conditioning
  objects.

(The score-margin and perturbation processes themselves are treated in
`PathFailureDecomposition`; here we only need the resulting failure event
`marginFailureSet`, together with the deterministic consequence that off this
event the two perturbed trees follow the same path, so their connection
probabilities do not depend on the conditioned response pair.  That consequence
is exactly the hypothesis `hstable₁`/`hstable₂` below.)

## Chain

1. `integral_connection_diff_le_two_measure_failure`: off the failure set the
   integrand vanishes, on the failure set it is at most `2`, so the coupling
   integral is at most `2 * μ(failure)`.
2. `abs_connection_diff_le` / `connection_instability_bound`: with
   `abs_integral_connection_change_le` this gives `|G a - G b| ≤ 2 * aSeq n`.
3. `connection_variance_bound`: `integral_connection_conditioning_variance_le`
   turns this into a variance bound `≤ 4 * (aSeq n)^2`.
4. `expectedSqMaxConnection_le`: `integral_maxAbsCentered_sq_le` gives the same
   bound for the expected squared maximum over the finite family of pairs, with
   the maximum *inside* the expectation.
5. `h2_rate_from_margin_failure` and `h2_rate_with_sbv_prefactor`: the asymptotic
   assembly from `H2RateAssembly`.

No conditional-expectation axiom and no independence assumption are used.
The anti-concentration and off-failure stability statements remain explicit
hypotheses.  Consequently the module proves a conditional H2-shaped rate
assembly; it does not prove H2.1 for an implemented CART or Breiman forest.
-/

namespace BRTC.CART

open MeasureTheory Filter Topology

variable {α Ω node J : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- The event that a margin failure occurs at some node available at sample
size `n`. -/
def marginFailureSet (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (n : ℕ) : Set Ω :=
  ⋃ v ∈ nodes n, badMargin v

theorem measurableSet_marginFailureSet
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v)) (n : ℕ) :
    MeasurableSet (marginFailureSet nodes badMargin n) :=
  MeasurableSet.biUnion (nodes n).countable_toSet fun v _ => hbad v

/-- **Step 1.**  If two `[0,1]`-valued connection probabilities agree off the
margin-failure set, then their coupling integral is at most twice the
probability of that set. -/
theorem integral_connection_diff_le_two_measure_failure
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v))
    (w₁ w₂ : α → Ω → ℝ)
    (hw₁_int : ∀ a, Integrable (w₁ a) μ)
    (hw₂_int : ∀ a, Integrable (w₂ a) μ)
    (hw₁_range : ∀ a, ∀ᵐ u ∂μ, w₁ a u ∈ Set.Icc (0 : ℝ) 1)
    (hw₂_range : ∀ a, ∀ᵐ u ∂μ, w₂ a u ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ)
    (hstable₁ : ∀ a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      w₁ a u = w₁ b u)
    (hstable₂ : ∀ a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      w₂ a u = w₂ b u)
    (a b : α) :
    (∫ u, (|w₁ a u - w₁ b u| + |w₂ a u - w₂ b u|) ∂μ)
      ≤ 2 * (μ (marginFailureSet nodes badMargin n)).toReal := by
  set S : Set Ω := marginFailureSet nodes badMargin n with hSdef
  have hS : MeasurableSet S := measurableSet_marginFailureSet nodes badMargin hbad n
  have hf_int : Integrable (fun u => |w₁ a u - w₁ b u| + |w₂ a u - w₂ b u|) μ :=
    (((hw₁_int a).sub (hw₁_int b)).abs).add (((hw₂_int a).sub (hw₂_int b)).abs)
  have hind_int : Integrable (S.indicator (fun _ => (2 : ℝ))) μ :=
    (integrable_const (2 : ℝ)).indicator hS
  have hle : ∀ᵐ u ∂μ, |w₁ a u - w₁ b u| + |w₂ a u - w₂ b u|
      ≤ S.indicator (fun _ => (2 : ℝ)) u := by
    filter_upwards [hw₁_range a, hw₁_range b, hw₂_range a, hw₂_range b]
      with u h1a h1b h2a h2b
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      have e1 : |w₁ a u - w₁ b u| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1a.1, h1a.2, h1b.1, h1b.2],
          by linarith [h1a.1, h1a.2, h1b.1, h1b.2]⟩
      have e2 : |w₂ a u - w₂ b u| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h2a.1, h2a.2, h2b.1, h2b.2],
          by linarith [h2a.1, h2a.2, h2b.1, h2b.2]⟩
      linarith
    · rw [Set.indicator_of_notMem hu, hstable₁ a b u hu, hstable₂ a b u hu]
      simp
  calc (∫ u, (|w₁ a u - w₁ b u| + |w₂ a u - w₂ b u|) ∂μ)
      ≤ ∫ u, S.indicator (fun _ => (2 : ℝ)) u ∂μ :=
        integral_mono_ae hf_int hind_int hle
    _ = μ.real S • (2 : ℝ) := integral_indicator_const _ hS
    _ = 2 * (μ S).toReal := by
        simp [measureReal_def, smul_eq_mul, mul_comm]

/-- **Step 2.**  The conditional connection functional has oscillation at most
`2 * aSeq n`, where `aSeq n` is the *assumed* anti-concentration bound. -/
theorem connection_instability_bound
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v))
    (w₁ w₂ : α → Ω → ℝ)
    (hw₁_int : ∀ a, Integrable (w₁ a) μ)
    (hw₂_int : ∀ a, Integrable (w₂ a) μ)
    (hw₁_range : ∀ a, ∀ᵐ u ∂μ, w₁ a u ∈ Set.Icc (0 : ℝ) 1)
    (hw₂_range : ∀ a, ∀ᵐ u ∂μ, w₂ a u ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (aSeq : ℕ → ℝ) (haSeq : 0 ≤ aSeq n)
    (h_anti_conc : μ (marginFailureSet nodes badMargin n)
      ≤ ENNReal.ofReal (aSeq n))
    (hstable₁ : ∀ a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      w₁ a u = w₁ b u)
    (hstable₂ : ∀ a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      w₂ a u = w₂ b u)
    (a b : α) :
    |connectionFunctional μ w₁ w₂ a - connectionFunctional μ w₁ w₂ b|
      ≤ 2 * aSeq n := by
  have hmeas : (μ (marginFailureSet nodes badMargin n)).toReal ≤ aSeq n :=
    ENNReal.toReal_le_of_le_ofReal haSeq h_anti_conc
  have hcoupling : (∫ u, (|w₁ a u - w₁ b u| + |w₂ a u - w₂ b u|) ∂μ)
      ≤ 2 * aSeq n := by
    refine le_trans (integral_connection_diff_le_two_measure_failure μ nodes
      badMargin hbad w₁ w₂ hw₁_int hw₂_int hw₁_range hw₂_range n hstable₁
      hstable₂ a b) ?_
    linarith
  exact le_trans
    (abs_integral_connection_change_le μ (w₁ a) (w₁ b) (w₂ a) (w₂ b)
      (hw₁_int a) (hw₁_int b) (hw₂_int a) (hw₂_int b)
      (hw₁_range a) (hw₁_range b) (hw₂_range a) (hw₂_range b))
    hcoupling

/-- **Step 3.**  The conditioning variance bound for a single connection pair. -/
theorem connection_variance_bound
    (κ : Measure α) [IsProbabilityMeasure κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v))
    (w₁ w₂ : α → Ω → ℝ)
    (hw₁_int : ∀ a, Integrable (w₁ a) μ)
    (hw₂_int : ∀ a, Integrable (w₂ a) μ)
    (hw₁_range : ∀ a, ∀ᵐ u ∂μ, w₁ a u ∈ Set.Icc (0 : ℝ) 1)
    (hw₂_range : ∀ a, ∀ᵐ u ∂μ, w₂ a u ∈ Set.Icc (0 : ℝ) 1)
    (hG_int : Integrable (connectionFunctional μ w₁ w₂) κ)
    (hG_sq : Integrable (fun a => (connectionFunctional μ w₁ w₂ a) ^ 2) κ)
    (n : ℕ) (aSeq : ℕ → ℝ) (haSeq : 0 ≤ aSeq n)
    (h_anti_conc : μ (marginFailureSet nodes badMargin n)
      ≤ ENNReal.ofReal (aSeq n))
    (hstable₁ : ∀ a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      w₁ a u = w₁ b u)
    (hstable₂ : ∀ a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      w₂ a u = w₂ b u) :
    (∫ a, (connectionFunctional μ w₁ w₂ a
        - ∫ b, connectionFunctional μ w₁ w₂ b ∂κ) ^ 2 ∂κ)
      ≤ 4 * (aSeq n) ^ 2 := by
  have hcoupling : ∀ a b,
      (∫ u, (|w₁ a u - w₁ b u| + |w₂ a u - w₂ b u|) ∂μ) ≤ 2 * aSeq n := by
    intro a b
    refine le_trans (integral_connection_diff_le_two_measure_failure μ nodes
      badMargin hbad w₁ w₂ hw₁_int hw₂_int hw₁_range hw₂_range n hstable₁
      hstable₂ a b) ?_
    have := ENNReal.toReal_le_of_le_ofReal haSeq h_anti_conc
    linarith
  have hvar := integral_connection_conditioning_variance_le κ μ w₁ w₂
    (2 * aSeq n) hw₁_int hw₂_int hw₁_range hw₂_range hG_int hG_sq
    (by linarith) hcoupling
  nlinarith [hvar, sq_nonneg (aSeq n)]

/-- The expected squared maximum, over a nonempty finite family of connection
pairs, of the centered conditional connection functional.  The maximum is taken
*inside* the expectation. -/
noncomputable def expectedSqMaxConnection
    (κ : Measure α) (μ : Measure Ω)
    (Jset : Finset J) (hJ : Jset.Nonempty)
    (z₁ z₂ : J → α → Ω → ℝ) : ℝ :=
  ∫ a, (maxAbsCentered Jset hJ
      (fun j => connectionFunctional μ (z₁ j) (z₂ j))
      (fun j => ∫ b, connectionFunctional μ (z₁ j) (z₂ j) b ∂κ) a) ^ 2 ∂κ

theorem expectedSqMaxConnection_nonneg
    (κ : Measure α) (μ : Measure Ω)
    (Jset : Finset J) (hJ : Jset.Nonempty)
    (z₁ z₂ : J → α → Ω → ℝ) :
    0 ≤ expectedSqMaxConnection κ μ Jset hJ z₁ z₂ :=
  integral_nonneg fun _ => sq_nonneg _

/-- **Step 4.**  The H2-style envelope for the finite family of connection
pairs: the expected squared maximum centered connection probability is at most
`4 * (aSeq n)^2`. -/
theorem expectedSqMaxConnection_le
    (κ : Measure α) [IsProbabilityMeasure κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v))
    (Jset : Finset J) (hJ : Jset.Nonempty)
    (z₁ z₂ : J → α → Ω → ℝ)
    (hz₁_int : ∀ j a, Integrable (z₁ j a) μ)
    (hz₂_int : ∀ j a, Integrable (z₂ j a) μ)
    (hz₁_range : ∀ j a, ∀ᵐ u ∂μ, z₁ j a u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂_range : ∀ j a, ∀ᵐ u ∂μ, z₂ j a u ∈ Set.Icc (0 : ℝ) 1)
    (hG_meas : ∀ j, Measurable (connectionFunctional μ (z₁ j) (z₂ j)))
    (hG_int : ∀ j, Integrable (connectionFunctional μ (z₁ j) (z₂ j)) κ)
    (n : ℕ) (aSeq : ℕ → ℝ) (haSeq : 0 ≤ aSeq n)
    (h_anti_conc : μ (marginFailureSet nodes badMargin n)
      ≤ ENNReal.ofReal (aSeq n))
    (hstable₁ : ∀ j a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      z₁ j a u = z₁ j b u)
    (hstable₂ : ∀ j a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      z₂ j a u = z₂ j b u) :
    expectedSqMaxConnection κ μ Jset hJ z₁ z₂ ≤ 4 * (aSeq n) ^ 2 := by
  have hosc : ∀ j ∈ Jset, ∀ a b,
      |connectionFunctional μ (z₁ j) (z₂ j) a
        - connectionFunctional μ (z₁ j) (z₂ j) b| ≤ 2 * aSeq n := by
    intro j _ a b
    exact connection_instability_bound μ nodes badMargin hbad (z₁ j) (z₂ j)
      (hz₁_int j) (hz₂_int j) (hz₁_range j) (hz₂_range j) n aSeq haSeq
      h_anti_conc (hstable₁ j) (hstable₂ j) a b
  have hmain := integral_maxAbsCentered_sq_le κ Jset hJ
    (fun j => connectionFunctional μ (z₁ j) (z₂ j))
    (fun j => ∫ b, connectionFunctional μ (z₁ j) (z₂ j) b ∂κ)
    (fun j _ => hG_meas j) (fun j _ => hG_int j) (fun _ _ => rfl) hosc
    (by linarith)
  calc expectedSqMaxConnection κ μ Jset hJ z₁ z₂ ≤ (2 * aSeq n) ^ 2 := hmain
    _ = 4 * (aSeq n) ^ 2 := by ring

/-- **Step 5: the asymptotic H2.1 rate for the assembled quantity.**

`aSeq` is an *assumed* anti-concentration bound: `h_anti_conc` states that the
probability of a margin failure somewhere along the path at sample size `n` is
at most `aSeq n`.  It is a hypothesis, not a result of this development.  Given
it, and given that the logarithmic prefactor satisfies `L n * (aSeq n)^2 → 0`,
the H2.1 quantity `L n * E n` tends to `0`. -/
theorem h2_rate_from_margin_failure
    (κ : Measure α) [IsProbabilityMeasure κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v))
    (Jset : Finset J) (hJ : Jset.Nonempty)
    (z₁ z₂ : ℕ → J → α → Ω → ℝ)
    (hz₁_int : ∀ n j a, Integrable (z₁ n j a) μ)
    (hz₂_int : ∀ n j a, Integrable (z₂ n j a) μ)
    (hz₁_range : ∀ n j a, ∀ᵐ u ∂μ, z₁ n j a u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂_range : ∀ n j a, ∀ᵐ u ∂μ, z₂ n j a u ∈ Set.Icc (0 : ℝ) 1)
    (hG_meas : ∀ n j, Measurable (connectionFunctional μ (z₁ n j) (z₂ n j)))
    (hG_int : ∀ n j, Integrable (connectionFunctional μ (z₁ n j) (z₂ n j)) κ)
    (aSeq L : ℕ → ℝ) (haSeq : ∀ n, 0 ≤ aSeq n) (hL : ∀ n, 0 ≤ L n)
    (h_anti_conc : ∀ n, μ (marginFailureSet nodes badMargin n)
      ≤ ENNReal.ofReal (aSeq n))
    (hstable₁ : ∀ n j a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      z₁ n j a u = z₁ n j b u)
    (hstable₂ : ∀ n j a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      z₂ n j a u = z₂ n j b u)
    (h_rate : Tendsto (fun n => L n * (aSeq n) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun n => L n * expectedSqMaxConnection κ μ Jset hJ (z₁ n) (z₂ n))
      atTop (𝓝 0) := by
  refine h2_rate_of_uniform_connection_instability L aSeq
    (fun n => expectedSqMaxConnection κ μ Jset hJ (z₁ n) (z₂ n)) hL haSeq
    (fun n => expectedSqMaxConnection_nonneg κ μ Jset hJ (z₁ n) (z₂ n))
    (fun n => ?_) h_rate
  exact expectedSqMaxConnection_le κ μ nodes badMargin hbad Jset hJ (z₁ n)
    (z₂ n) (hz₁_int n) (hz₂_int n) (hz₁_range n) (hz₂_range n) (hG_meas n)
    (hG_int n) n aSeq (haSeq n) (h_anti_conc n) (hstable₁ n) (hstable₂ n)

/-- **Corollary with the SBV logarithmic prefactor.**

Here `L n = (Real.log (a n))^(2 * p - 2) * (Real.log n)^2` with natural-number
exponents (so `2 * p - 2` is truncated subtraction).  Again, the
anti-concentration bound `aSeq` is assumed, not derived. -/
theorem h2_rate_with_sbv_prefactor
    (κ : Measure α) [IsProbabilityMeasure κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset node) (badMargin : node → Set Ω)
    (hbad : ∀ v, MeasurableSet (badMargin v))
    (Jset : Finset J) (hJ : Jset.Nonempty)
    (z₁ z₂ : ℕ → J → α → Ω → ℝ)
    (hz₁_int : ∀ n j a, Integrable (z₁ n j a) μ)
    (hz₂_int : ∀ n j a, Integrable (z₂ n j a) μ)
    (hz₁_range : ∀ n j a, ∀ᵐ u ∂μ, z₁ n j a u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂_range : ∀ n j a, ∀ᵐ u ∂μ, z₂ n j a u ∈ Set.Icc (0 : ℝ) 1)
    (hG_meas : ∀ n j, Measurable (connectionFunctional μ (z₁ n j) (z₂ n j)))
    (hG_int : ∀ n j, Integrable (connectionFunctional μ (z₁ n j) (z₂ n j)) κ)
    (p : ℕ) (aCount : ℕ → ℕ) (aSeq : ℕ → ℝ) (haSeq : ∀ n, 0 ≤ aSeq n)
    (h_anti_conc : ∀ n, μ (marginFailureSet nodes badMargin n)
      ≤ ENNReal.ofReal (aSeq n))
    (hstable₁ : ∀ n j a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      z₁ n j a u = z₁ n j b u)
    (hstable₂ : ∀ n j a b, ∀ u ∉ marginFailureSet nodes badMargin n,
      z₂ n j a u = z₂ n j b u)
    (h_rate : Tendsto
      (fun n => (Real.log (aCount n : ℝ)) ^ (2 * p - 2)
        * (Real.log (n : ℝ)) ^ 2 * (aSeq n) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun n => (Real.log (aCount n : ℝ)) ^ (2 * p - 2)
        * (Real.log (n : ℝ)) ^ 2
        * expectedSqMaxConnection κ μ Jset hJ (z₁ n) (z₂ n))
      atTop (𝓝 0) :=
  h2_rate_from_margin_failure κ μ nodes badMargin hbad Jset hJ z₁ z₂ hz₁_int
    hz₂_int hz₁_range hz₂_range hG_meas hG_int aSeq
    (fun n => (Real.log (aCount n : ℝ)) ^ (2 * p - 2)
      * (Real.log (n : ℝ)) ^ 2)
    haSeq (sbv_prefactor_nonneg p aCount) h_anti_conc hstable₁ hstable₂ h_rate

#print axioms integral_connection_diff_le_two_measure_failure
#print axioms connection_instability_bound
#print axioms connection_variance_bound
#print axioms expectedSqMaxConnection_le
#print axioms h2_rate_from_margin_failure
#print axioms h2_rate_with_sbv_prefactor

end BRTC.CART

