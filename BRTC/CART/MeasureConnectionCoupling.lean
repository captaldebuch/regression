import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic
import BRTC.CART.ConnectionCoupling

/-!
# Measure-theoretic form of the connection-coupling inequality

This is the integral analogue of `abs_weighted_connection_change_le`: for a
probability measure `μ` and four `[0,1]`-valued integrable functions,

  `|∫ z₁ z₂ - ∫ z₁' z₂'| ≤ ∫ (|z₁ - z₁'| + |z₂ - z₂'|)`.

All integrability obligations for the products and the differences are proved,
not assumed: the products are integrable because each factor is integrable and
the other factor is bounded by `1` almost everywhere.

This remains a **one-way inequality**.  No equality with the SBV H2.1 quantity
is claimed.
-/

namespace BRTC.CART

open MeasureTheory

/-- Integrability of a product of two functions when one is integrable and the
other lies in `[0,1]` almost everywhere. -/
theorem integrable_mul_of_range_icc
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_range : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine hg_int.bdd_mul (c := 1) hf_int.aestronglyMeasurable ?_
  filter_upwards [hf_range] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

/-- **Measure-theoretic connection-coupling inequality.**

For a probability measure `μ` and integrable `[0,1]`-valued functions, the
change of the integral of the product is at most the integral of the sum of the
coordinatewise changes.  One-way inequality only. -/
theorem abs_integral_connection_change_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z₁ z₁' z₂ z₂' : Ω → ℝ)
    (hz₁_int : Integrable z₁ μ)
    (hz₁'_int : Integrable z₁' μ)
    (hz₂_int : Integrable z₂ μ)
    (hz₂'_int : Integrable z₂' μ)
    (hz₁_range : ∀ᵐ ω ∂μ, z₁ ω ∈ Set.Icc (0 : ℝ) 1)
    (hz₁'_range : ∀ᵐ ω ∂μ, z₁' ω ∈ Set.Icc (0 : ℝ) 1)
    (hz₂_range : ∀ᵐ ω ∂μ, z₂ ω ∈ Set.Icc (0 : ℝ) 1)
    (hz₂'_range : ∀ᵐ ω ∂μ, z₂' ω ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ ω, z₁ ω * z₂ ω ∂μ)
       - ∫ ω, z₁' ω * z₂' ω ∂μ|
    ≤
    ∫ ω, (|z₁ ω - z₁' ω| + |z₂ ω - z₂' ω|) ∂μ := by
  have hprod : Integrable (fun ω => z₁ ω * z₂ ω) μ :=
    integrable_mul_of_range_icc μ z₁ z₂ hz₁_int hz₂_int hz₁_range
  have hprod' : Integrable (fun ω => z₁' ω * z₂' ω) μ :=
    integrable_mul_of_range_icc μ z₁' z₂' hz₁'_int hz₂'_int hz₁'_range
  have hdiff : Integrable (fun ω => |z₁ ω - z₁' ω| + |z₂ ω - z₂' ω|) μ :=
    ((hz₁_int.sub hz₁'_int).abs).add ((hz₂_int.sub hz₂'_int).abs)
  have hpt : ∀ᵐ ω ∂μ,
      |z₁ ω * z₂ ω - z₁' ω * z₂' ω| ≤ |z₁ ω - z₁' ω| + |z₂ ω - z₂' ω| := by
    filter_upwards [hz₁_range, hz₁'_range, hz₂_range, hz₂'_range] with ω h1 h1' h2 h2'
    exact abs_product_change_le_coordinate_changes _ _ _ _ h1 h1' h2 h2'
  calc |(∫ ω, z₁ ω * z₂ ω ∂μ) - ∫ ω, z₁' ω * z₂' ω ∂μ|
      = |∫ ω, (z₁ ω * z₂ ω - z₁' ω * z₂' ω) ∂μ| := by
        rw [integral_sub hprod hprod']
    _ ≤ ∫ ω, |z₁ ω * z₂ ω - z₁' ω * z₂' ω| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (|z₁ ω - z₁' ω| + |z₂ ω - z₂' ω|) ∂μ :=
        integral_mono_ae (hprod.sub hprod').abs hdiff hpt

#print axioms abs_integral_connection_change_le

end BRTC.CART

