import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# Measure-theoretic pairwise variance identity

For a probability measure `μ` and a real function `h` with `h` and `h^2`
integrable,

  `∫ x, (h x - ∫ y, h y ∂μ)^2 ∂μ = (1/2) * ∫ x, ∫ y, (h x - h y)^2 ∂μ ∂μ`.

## On the hypotheses

Both `Integrable h μ` and `Integrable (fun x => (h x)^2) μ` are stated
explicitly because the proof invokes them directly.  Under a probability
measure, square-integrability already implies integrability, so the first
hypothesis is mathematically redundant; it is retained here to keep the
linearity obligations explicit and avoid importing a separate `L² → L¹`
lemma.  The square-integrability hypothesis is load-bearing: without it the
two sides need not be finite and the `integral_add` / `integral_sub`
expansions used below would not be justified.

Given both hypotheses, no Fubini/Tonelli theorem is required at all: the inner
integral `∫ y, (h x - h y)^2 ∂μ` is computed pointwise in `x` by linearity, and
the resulting affine-in-`x` expression is then integrated once more.  In
particular no axiom for Fubini, independence, or conditional expectation is
introduced.
-/

namespace BRTC.CART

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The inner integral of the pairwise squared difference, computed pointwise.

`∫ y, (h x - h y)^2 ∂μ = (h x)^2 - 2 * h x * (∫ y, h y ∂μ) + ∫ y, (h y)^2 ∂μ`. -/
theorem integral_pairwise_sq_inner
    (μ : Measure α) [IsProbabilityMeasure μ]
    (h : α → ℝ) (hint : Integrable h μ)
    (hsq : Integrable (fun x => (h x) ^ 2) μ) (x : α) :
    ∫ y, (h x - h y) ^ 2 ∂μ
      = (h x) ^ 2 - 2 * h x * (∫ y, h y ∂μ) + ∫ y, (h y) ^ 2 ∂μ := by
  have hexp : ∀ y, (h x - h y) ^ 2
      = ((h x) ^ 2 - 2 * h x * h y) + (h y) ^ 2 := by
    intro y; ring
  have hint1 : Integrable (fun y => (h x) ^ 2 - 2 * h x * h y) μ :=
    (integrable_const ((h x) ^ 2)).sub (hint.const_mul (2 * h x))
  calc ∫ y, (h x - h y) ^ 2 ∂μ
      = ∫ y, (((h x) ^ 2 - 2 * h x * h y) + (h y) ^ 2) ∂μ := by
        simp_rw [hexp]
    _ = (∫ y, ((h x) ^ 2 - 2 * h x * h y) ∂μ) + ∫ y, (h y) ^ 2 ∂μ :=
        integral_add hint1 hsq
    _ = ((∫ _y, (h x) ^ 2 ∂μ) - ∫ y, 2 * h x * h y ∂μ) + ∫ y, (h y) ^ 2 ∂μ := by
        rw [integral_sub (integrable_const ((h x) ^ 2)) (hint.const_mul (2 * h x))]
    _ = (h x) ^ 2 - 2 * h x * (∫ y, h y ∂μ) + ∫ y, (h y) ^ 2 ∂μ := by
        rw [integral_const, integral_const_mul]
        simp

/-- The variance of `h` equals its second moment minus the square of its mean. -/
theorem integral_centered_sq_eq
    (μ : Measure α) [IsProbabilityMeasure μ]
    (h : α → ℝ) (hint : Integrable h μ)
    (hsq : Integrable (fun x => (h x) ^ 2) μ) :
    ∫ x, (h x - ∫ y, h y ∂μ) ^ 2 ∂μ
      = (∫ x, (h x) ^ 2 ∂μ) - (∫ y, h y ∂μ) ^ 2 := by
  set m : ℝ := ∫ y, h y ∂μ with hm
  have hexp : ∀ x, (h x - m) ^ 2 = ((h x) ^ 2 - 2 * m * h x) + m ^ 2 := by
    intro x; ring
  have hint1 : Integrable (fun x => (h x) ^ 2 - 2 * m * h x) μ :=
    hsq.sub (hint.const_mul (2 * m))
  calc ∫ x, (h x - m) ^ 2 ∂μ
      = ∫ x, (((h x) ^ 2 - 2 * m * h x) + m ^ 2) ∂μ := by simp_rw [hexp]
    _ = (∫ x, ((h x) ^ 2 - 2 * m * h x) ∂μ) + ∫ _x, m ^ 2 ∂μ :=
        integral_add hint1 (integrable_const _)
    _ = ((∫ x, (h x) ^ 2 ∂μ) - ∫ x, 2 * m * h x ∂μ) + ∫ _x, m ^ 2 ∂μ := by
        rw [integral_sub hsq (hint.const_mul (2 * m))]
    _ = (∫ x, (h x) ^ 2 ∂μ) - m ^ 2 := by
        rw [integral_const_mul, integral_const]
        simp [hm]
        ring

/-- **Measure-theoretic pairwise variance identity.**

For a probability measure `μ` and `h` with `h` and `h^2` integrable,
the variance of `h` is one half of the double integral of the pairwise squared
differences.  See the module docstring for why both integrability hypotheses
are stated explicitly. -/
theorem integral_centered_sq_eq_half_double_integral
    (μ : Measure α) [IsProbabilityMeasure μ]
    (h : α → ℝ) (hint : Integrable h μ)
    (hsq : Integrable (fun x => (h x) ^ 2) μ) :
    ∫ x, (h x - ∫ y, h y ∂μ) ^ 2 ∂μ
      = (1 / 2 : ℝ) * ∫ x, ∫ y, (h x - h y) ^ 2 ∂μ ∂μ := by
  set m : ℝ := ∫ y, h y ∂μ with hm
  set M : ℝ := ∫ y, (h y) ^ 2 ∂μ with hM
  have hinner : ∀ x, (∫ y, (h x - h y) ^ 2 ∂μ) = ((h x) ^ 2 - 2 * h x * m) + M :=
    fun x => integral_pairwise_sq_inner μ h hint hsq x
  have hint1 : Integrable (fun x => (h x) ^ 2 - 2 * h x * m) μ := by
    have : Integrable (fun x => 2 * m * h x) μ := hint.const_mul (2 * m)
    have h2 : Integrable (fun x => 2 * h x * m) μ := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using this
    exact hsq.sub h2
  have houter : (∫ x, ∫ y, (h x - h y) ^ 2 ∂μ ∂μ) = 2 * (M - m ^ 2) := by
    calc (∫ x, ∫ y, (h x - h y) ^ 2 ∂μ ∂μ)
        = ∫ x, (((h x) ^ 2 - 2 * h x * m) + M) ∂μ := by simp_rw [hinner]
      _ = (∫ x, ((h x) ^ 2 - 2 * h x * m) ∂μ) + ∫ _x, M ∂μ :=
          integral_add hint1 (integrable_const _)
      _ = ((∫ x, (h x) ^ 2 ∂μ) - ∫ x, 2 * h x * m ∂μ) + ∫ _x, M ∂μ := by
          rw [integral_sub hsq (by
            have : Integrable (fun x => 2 * m * h x) μ := hint.const_mul (2 * m)
            simpa [mul_comm, mul_assoc, mul_left_comm] using this)]
      _ = 2 * (M - m ^ 2) := by
          have h2 : (∫ x, 2 * h x * m ∂μ) = 2 * m * m := by
            have : (∫ x, 2 * h x * m ∂μ) = ∫ x, (2 * m) * h x ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
            rw [this, integral_const_mul, ← hm]
          rw [h2, integral_const]
          simp [← hM]
          ring
  rw [integral_centered_sq_eq μ h hint hsq, houter, ← hM, ← hm]
  ring

#print axioms integral_centered_sq_eq
#print axioms integral_centered_sq_eq_half_double_integral

end BRTC.CART

