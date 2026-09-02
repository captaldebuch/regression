import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic
import BRTC.CART.MeasureConnectionConditioning

/-!
# The finite maximum inside the expectation

H2.1 places a maximum over a finite family of index pairs *inside* the
expectation.  This module formalises exactly that: for a nonempty finite index
set `J`, a family `G : J → α → ℝ` and centering constants `mean : J → ℝ`,

  `maxAbsCentered J hJ G mean a = max_{j ∈ J} |G j a - mean j|`,

realised by `Finset.sup'` (so it is a genuine maximum of the finite family, not
an unspecified function, and it is evaluated at each point `a` before
integrating).

We prove:

1. the pointwise envelope `maxAbsCentered J hJ G mean a ≤ δ`, when
   `mean j = ∫ a, G j a ∂μ` and each `G j` has oscillation at most `δ`;
2. measurability of the maximum and integrability of its square, under the
   explicit measurability hypotheses Mathlib requires;
3. the H2-style envelope bound
   `∫ a, (maxAbsCentered J hJ G mean a)^2 ∂μ ≤ δ^2`.

The maximum of the family is never replaced by the maximum of the individual
expectations.
-/

namespace BRTC.CART

open MeasureTheory

variable {α J : Type*} [MeasurableSpace α]

/-- `maxAbsCentered Jset hJ G mean a = max_{j ∈ Jset} |G j a - mean j|`,
the maximum over a nonempty finite index set of the centered absolute
deviations, taken pointwise in `a`. -/
noncomputable def maxAbsCentered
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ) :
    α → ℝ :=
  fun a => Jset.sup' hJ fun j => |G j a - mean j|

theorem maxAbsCentered_nonneg
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ)
    (a : α) : 0 ≤ maxAbsCentered Jset hJ G mean a := by
  obtain ⟨j, hj⟩ := hJ
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun j => |G j a - mean j|) hj)

theorem maxAbsCentered_le_of_forall
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ)
    {δ : ℝ} {a : α} (h : ∀ j ∈ Jset, |G j a - mean j| ≤ δ) :
    maxAbsCentered Jset hJ G mean a ≤ δ :=
  Finset.sup'_le hJ _ h

/-- A function with uniformly bounded oscillation stays within `δ` of its mean. -/
theorem abs_sub_integral_le_of_oscillation
    (μ : Measure α) [IsProbabilityMeasure μ]
    (g : α → ℝ) (hg : Integrable g μ) {δ : ℝ}
    (hosc : ∀ a b, |g a - g b| ≤ δ) (a : α) :
    |g a - ∫ b, g b ∂μ| ≤ δ := by
  have hrepr : g a - (∫ b, g b ∂μ) = ∫ b, (g a - g b) ∂μ := by
    rw [integral_sub (integrable_const (g a)) hg, integral_const]
    simp
  have hint : Integrable (fun b => |g a - g b|) μ :=
    ((integrable_const (g a)).sub hg).abs
  calc |g a - ∫ b, g b ∂μ| = |∫ b, (g a - g b) ∂μ| := by rw [hrepr]
    _ ≤ ∫ b, |g a - g b| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _b, δ ∂μ := integral_mono hint (integrable_const δ) fun b => hosc a b
    _ = δ := by simp

/-- **Pointwise envelope.** If each member of the finite family has oscillation
at most `δ` and is centered at its own mean, then the finite maximum of the
centered absolute deviations is at most `δ` at every point.

The hypothesis `0 ≤ δ` is kept as requested; it is not needed here, since it
already follows from the oscillation hypothesis on a nonempty index set. -/
theorem maxAbsCentered_le
    (μ : Measure α) [IsProbabilityMeasure μ]
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ)
    {δ : ℝ}
    (hint : ∀ j ∈ Jset, Integrable (G j) μ)
    (hmean : ∀ j ∈ Jset, mean j = ∫ a, G j a ∂μ)
    (hosc : ∀ j ∈ Jset, ∀ a b, |G j a - G j b| ≤ δ)
    (hδ : 0 ≤ δ) (a : α) :
    maxAbsCentered Jset hJ G mean a ≤ δ := by
  refine maxAbsCentered_le_of_forall Jset hJ G mean fun j hj => ?_
  rw [hmean j hj]
  exact abs_sub_integral_le_of_oscillation μ (G j) (hint j hj) (hosc j hj) a

/-- Measurability of the finite maximum. -/
theorem measurable_maxAbsCentered
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ)
    (hmeas : ∀ j ∈ Jset, Measurable (G j)) :
    Measurable (maxAbsCentered Jset hJ G mean) := by
  have heq : maxAbsCentered Jset hJ G mean
      = Jset.sup' hJ fun j => fun a => |G j a - mean j| := by
    funext a
    exact (Finset.sup'_apply hJ (fun j => fun a => |G j a - mean j|) a).symm
  rw [heq]
  exact Finset.measurable_sup' hJ fun j hj => ((hmeas j hj).sub measurable_const).abs

/-- Integrability of the square of the finite maximum, from measurability and
the pointwise envelope. -/
theorem integrable_maxAbsCentered_sq
    (μ : Measure α) [IsProbabilityMeasure μ]
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ)
    {δ : ℝ}
    (hmeas : ∀ j ∈ Jset, Measurable (G j))
    (hint : ∀ j ∈ Jset, Integrable (G j) μ)
    (hmean : ∀ j ∈ Jset, mean j = ∫ a, G j a ∂μ)
    (hosc : ∀ j ∈ Jset, ∀ a b, |G j a - G j b| ≤ δ)
    (hδ : 0 ≤ δ) :
    Integrable (fun a => (maxAbsCentered Jset hJ G mean a) ^ 2) μ := by
  have hm : Measurable (maxAbsCentered Jset hJ G mean) :=
    measurable_maxAbsCentered Jset hJ G mean hmeas
  refine Integrable.mono' (integrable_const (δ ^ 2))
    ((hm.pow_const 2).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun a => ?_
  have h0 : 0 ≤ maxAbsCentered Jset hJ G mean a :=
    maxAbsCentered_nonneg Jset hJ G mean a
  have h1 : maxAbsCentered Jset hJ G mean a ≤ δ :=
    maxAbsCentered_le μ Jset hJ G mean hint hmean hosc hδ a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

/-- **H2-style envelope bound.** The expected squared finite maximum of the
centered family is at most `δ²`.  The maximum is taken inside the integral. -/
theorem integral_maxAbsCentered_sq_le
    (μ : Measure α) [IsProbabilityMeasure μ]
    (Jset : Finset J) (hJ : Jset.Nonempty) (G : J → α → ℝ) (mean : J → ℝ)
    {δ : ℝ}
    (hmeas : ∀ j ∈ Jset, Measurable (G j))
    (hint : ∀ j ∈ Jset, Integrable (G j) μ)
    (hmean : ∀ j ∈ Jset, mean j = ∫ a, G j a ∂μ)
    (hosc : ∀ j ∈ Jset, ∀ a b, |G j a - G j b| ≤ δ)
    (hδ : 0 ≤ δ) :
    (∫ a, (maxAbsCentered Jset hJ G mean a) ^ 2 ∂μ) ≤ δ ^ 2 := by
  have hsq : Integrable (fun a => (maxAbsCentered Jset hJ G mean a) ^ 2) μ :=
    integrable_maxAbsCentered_sq μ Jset hJ G mean hmeas hint hmean hosc hδ
  have hbound : ∀ a, (maxAbsCentered Jset hJ G mean a) ^ 2 ≤ δ ^ 2 := by
    intro a
    have h0 : 0 ≤ maxAbsCentered Jset hJ G mean a :=
      maxAbsCentered_nonneg Jset hJ G mean a
    have h1 : maxAbsCentered Jset hJ G mean a ≤ δ :=
      maxAbsCentered_le μ Jset hJ G mean hint hmean hosc hδ a
    nlinarith
  have := integral_mono hsq (integrable_const (δ ^ 2)) hbound
  simpa using this

#print axioms maxAbsCentered_le
#print axioms measurable_maxAbsCentered
#print axioms integrable_maxAbsCentered_sq
#print axioms integral_maxAbsCentered_sq_le

end BRTC.CART

