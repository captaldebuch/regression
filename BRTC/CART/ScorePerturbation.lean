import Mathlib
import BRTC.CART.VarianceGain

/-!
# Exact perturbation formulas for the CART gain

The CART gain, expressed through child counts and child response sums, is a
quadratic function of each child sum.  We record the exact first/second order
expansion when one child's sum is shifted by `Δ`, and the resulting absolute
value bounds.  The bounds keep both the linear term in `|Δ|` and the quadratic
term `Δ^2`; no asymptotic simplification is claimed.
-/

namespace BRTC.CART

/-- CART gain written in terms of child sizes `nL, nR`, total weight `N` and
child response sums `sumL, sumR`. -/
noncomputable def cartGainFromSums
    (nL nR N sumL sumR : ℝ) : ℝ :=
  (nL * nR / N^2) * (sumL / nL - sumR / nR)^2

/-- Exact effect of shifting the left child's response sum by `Δ`. -/
theorem cartGain_replace_left_exact
    (nL nR N sumL sumR Δ : ℝ)
    (hnL : nL ≠ 0) (hnR : nR ≠ 0) (hN : N ≠ 0) :
    cartGainFromSums nL nR N (sumL + Δ) sumR
      - cartGainFromSums nL nR N sumL sumR
    =
      (2 * nR / N^2) * (sumL / nL - sumR / nR) * Δ
      + (nR / (nL * N^2)) * Δ^2 := by
  unfold cartGainFromSums
  field_simp
  ring

/-- Exact effect of shifting the right child's response sum by `Δ`. -/
theorem cartGain_replace_right_exact
    (nL nR N sumL sumR Δ : ℝ)
    (hnL : nL ≠ 0) (hnR : nR ≠ 0) (hN : N ≠ 0) :
    cartGainFromSums nL nR N sumL (sumR + Δ)
      - cartGainFromSums nL nR N sumL sumR
    =
      (-2 * nL / N^2) * (sumL / nL - sumR / nR) * Δ
      + (nL / (nR * N^2)) * Δ^2 := by
  unfold cartGainFromSums
  field_simp
  ring

/-- Absolute value bound for a left-child perturbation.  Both the linear term
in `|Δ|` and the quadratic term in `Δ^2` are retained. -/
theorem abs_cartGain_replace_left_le
    (nL nR N sumL sumR Δ : ℝ)
    (hnL : 0 < nL) (hnR : 0 < nR) (hN : 0 < N) :
    |cartGainFromSums nL nR N (sumL + Δ) sumR
      - cartGainFromSums nL nR N sumL sumR|
    ≤ (2 * nR / N^2) * |sumL / nL - sumR / nR| * |Δ|
      + (nR / (nL * N^2)) * Δ^2 := by
  rw [cartGain_replace_left_exact nL nR N sumL sumR Δ hnL.ne' hnR.ne' hN.ne']
  refine (abs_add_le _ _).trans ?_
  have h1 : |(2 * nR / N^2) * (sumL / nL - sumR / nR) * Δ|
      = (2 * nR / N^2) * |sumL / nL - sumR / nR| * |Δ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * nR / N^2)]
  have h2 : |(nR / (nL * N^2)) * Δ^2| = (nR / (nL * N^2)) * Δ^2 := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (nR / (nL * N^2)) * Δ^2)]
  rw [h1, h2]

/-- Absolute value bound for a right-child perturbation.  Both the linear term
in `|Δ|` and the quadratic term in `Δ^2` are retained. -/
theorem abs_cartGain_replace_right_le
    (nL nR N sumL sumR Δ : ℝ)
    (hnL : 0 < nL) (hnR : 0 < nR) (hN : 0 < N) :
    |cartGainFromSums nL nR N sumL (sumR + Δ)
      - cartGainFromSums nL nR N sumL sumR|
    ≤ (2 * nL / N^2) * |sumL / nL - sumR / nR| * |Δ|
      + (nL / (nR * N^2)) * Δ^2 := by
  rw [cartGain_replace_right_exact nL nR N sumL sumR Δ hnL.ne' hnR.ne' hN.ne']
  refine (abs_add_le _ _).trans ?_
  have h1 : |(-2 * nL / N^2) * (sumL / nL - sumR / nR) * Δ|
      = (2 * nL / N^2) * |sumL / nL - sumR / nR| * |Δ| := by
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ N^2)]
    have : |(-2 : ℝ) * nL| = 2 * nL := by
      rw [abs_mul, abs_of_nonneg hnL.le]
      norm_num
    rw [this]
  have h2 : |(nL / (nR * N^2)) * Δ^2| = (nL / (nR * N^2)) * Δ^2 := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (nL / (nR * N^2)) * Δ^2)]
  rw [h1, h2]

#print axioms cartGain_replace_left_exact
#print axioms cartGain_replace_right_exact
#print axioms abs_cartGain_replace_left_le
#print axioms abs_cartGain_replace_right_le

end BRTC.CART

