import BRTC.CART.MeasureConnectionCoupling
import BRTC.CART.MeasureVarianceBridge

/-!
# Product-space representation of the connection-conditioning step

We work with two probability spaces:

* `α`, representing the conditioned response pair;
* `υ`, representing the remaining responses and the tree randomization.

For `z₁ z₂ : α → υ → ℝ` we consider the conditional connection functional

  `G a = ∫ u, z₁ a u * z₂ a u ∂ν`,

and prove that a uniform coupling bound `δ` on the pairs `(a, b)` forces the
centered second moment of `G` under `μ` to be at most `δ² / 2`.

The argument is:

* `abs_integral_connection_change_le` turns the coupling hypothesis into the
  pointwise oscillation bound `|G a - G b| ≤ δ`;
* `integral_centered_sq_eq_half_double_integral` rewrites the centered second
  moment as one half of the double integral of the pairwise squared
  differences;
* each pairwise squared difference is at most `δ²`, and `μ` is a probability
  measure, so the double integral is at most `δ²`.

**Scope.**  This is a *product-space representation* of the conditioning
mechanism: conditioning on the response pair is modelled by the outer variable
`a`, and averaging over the remaining randomness by the inner integral against
`ν`.  It is not yet the exact SBV H2.1 theorem, and no conditional-expectation
axiom is introduced anywhere.
-/

namespace BRTC.CART

open MeasureTheory

variable {α υ : Type*} [MeasurableSpace α] [MeasurableSpace υ]

/-- The conditional connection functional `G a = ∫ u, z₁ a u * z₂ a u ∂ν`. -/
noncomputable def connectionFunctional
    (ν : Measure υ) (z₁ z₂ : α → υ → ℝ) : α → ℝ :=
  fun a => ∫ u, z₁ a u * z₂ a u ∂ν

/-- If `h` and `h²` are integrable then so is `x ↦ (c - h x)²`. -/
theorem integrable_const_sub_sq
    (μ : Measure α) [IsFiniteMeasure μ]
    (h : α → ℝ) (hint : Integrable h μ)
    (hsq : Integrable (fun x => (h x) ^ 2) μ) (c : ℝ) :
    Integrable (fun x => (c - h x) ^ 2) μ := by
  have h1 : Integrable (fun x => c ^ 2 - 2 * c * h x + (h x) ^ 2) μ :=
    ((integrable_const (c ^ 2)).sub (hint.const_mul (2 * c))).add hsq
  exact h1.congr (Filter.Eventually.of_forall fun x => by ring)

/-- **Uniform coupling forces small conditional oscillation.**

Under the product-space hypotheses, the conditional connection functional
satisfies `|G a - G b| ≤ δ` for all `a b`. -/
theorem abs_connectionFunctional_sub_le
    (ν : Measure υ) [IsProbabilityMeasure ν]
    (z₁ z₂ : α → υ → ℝ) (δ : ℝ)
    (hz₁_int : ∀ a, Integrable (z₁ a) ν)
    (hz₂_int : ∀ a, Integrable (z₂ a) ν)
    (hz₁_range : ∀ a, ∀ᵐ u ∂ν, z₁ a u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂_range : ∀ a, ∀ᵐ u ∂ν, z₂ a u ∈ Set.Icc (0 : ℝ) 1)
    (hcoupling : ∀ a b,
      (∫ u, (|z₁ a u - z₁ b u| + |z₂ a u - z₂ b u|) ∂ν) ≤ δ)
    (a b : α) :
    |connectionFunctional ν z₁ z₂ a - connectionFunctional ν z₁ z₂ b| ≤ δ :=
  le_trans
    (abs_integral_connection_change_le ν (z₁ a) (z₁ b) (z₂ a) (z₂ b)
      (hz₁_int a) (hz₁_int b) (hz₂_int a) (hz₂_int b)
      (hz₁_range a) (hz₁_range b) (hz₂_range a) (hz₂_range b))
    (hcoupling a b)

/-- **Conditioning bound in the product-space representation.**

If the conditional connection functional `G` has uniform pairwise oscillation
at most `δ`, then its centered second moment under `μ` is at most `δ² / 2`.

This is a product-space representation of the conditioning mechanism, not yet
the exact SBV H2.1 theorem. -/
theorem integral_connection_conditioning_variance_le
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure υ) [IsProbabilityMeasure ν]
    (z₁ z₂ : α → υ → ℝ) (δ : ℝ)
    (hz₁_int : ∀ a, Integrable (z₁ a) ν)
    (hz₂_int : ∀ a, Integrable (z₂ a) ν)
    (hz₁_range : ∀ a, ∀ᵐ u ∂ν, z₁ a u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂_range : ∀ a, ∀ᵐ u ∂ν, z₂ a u ∈ Set.Icc (0 : ℝ) 1)
    (hG_int : Integrable (connectionFunctional ν z₁ z₂) μ)
    (hG_sq : Integrable (fun a => (connectionFunctional ν z₁ z₂ a) ^ 2) μ)
    (hδ : 0 ≤ δ)
    (hcoupling : ∀ a b,
      (∫ u, (|z₁ a u - z₁ b u| + |z₂ a u - z₂ b u|) ∂ν) ≤ δ) :
    (∫ a, (connectionFunctional ν z₁ z₂ a
        - ∫ b, connectionFunctional ν z₁ z₂ b ∂μ) ^ 2 ∂μ)
      ≤ δ ^ 2 / 2 := by
  set G : α → ℝ := connectionFunctional ν z₁ z₂ with hGdef
  -- pointwise oscillation bound
  have hosc : ∀ a b, |G a - G b| ≤ δ := fun a b =>
    abs_connectionFunctional_sub_le ν z₁ z₂ δ hz₁_int hz₂_int hz₁_range hz₂_range
      hcoupling a b
  have hsqle : ∀ a b, (G a - G b) ^ 2 ≤ δ ^ 2 := by
    intro a b
    have h := hosc a b
    have habs : |G a - G b| ^ 2 = (G a - G b) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (G a - G b)]
  -- the inner integral, bounded by `δ²` for each `a`
  have hinner_int : ∀ a, Integrable (fun b => (G a - G b) ^ 2) μ := fun a =>
    integrable_const_sub_sq μ G hG_int hG_sq (G a)
  have hinner_le : ∀ a, (∫ b, (G a - G b) ^ 2 ∂μ) ≤ δ ^ 2 := by
    intro a
    have := integral_mono (hinner_int a) (integrable_const (δ ^ 2))
      (fun b => hsqle a b)
    simpa using this
  -- the inner integral is an integrable function of `a`
  set m : ℝ := ∫ b, G b ∂μ with hm
  set M : ℝ := ∫ b, (G b) ^ 2 ∂μ with hM
  have hformula : ∀ a, (∫ b, (G a - G b) ^ 2 ∂μ)
      = (G a) ^ 2 - 2 * G a * m + M := fun a =>
    integral_pairwise_sq_inner μ G hG_int hG_sq a
  have houter_int : Integrable (fun a => ∫ b, (G a - G b) ^ 2 ∂μ) μ := by
    have h1 : Integrable (fun a => (G a) ^ 2 - 2 * G a * m + M) μ := by
      have h2 : Integrable (fun a => 2 * G a * m) μ := by
        have := hG_int.const_mul (2 * m)
        exact this.congr (Filter.Eventually.of_forall fun a => by ring)
      exact (hG_sq.sub h2).add (integrable_const M)
    exact h1.congr (Filter.Eventually.of_forall fun a => (hformula a).symm)
  -- assemble
  have hdouble : (∫ a, ∫ b, (G a - G b) ^ 2 ∂μ ∂μ) ≤ δ ^ 2 := by
    have := integral_mono houter_int (integrable_const (δ ^ 2)) hinner_le
    simpa using this
  rw [integral_centered_sq_eq_half_double_integral μ G hG_int hG_sq]
  linarith

#print axioms abs_connectionFunctional_sub_le
#print axioms integral_connection_conditioning_variance_le

end BRTC.CART

