import Mathlib
import BRTC.CART.ScorePerturbation

/-!
# A `B²/N` nodewise bound for a single-response wobble

Starting from the exact perturbation formulas of
`BRTC/CART/ScorePerturbation.lean`, we show that if the child mean gap and the
shift `Δ` are both bounded by `2 * B`, and if the perturbed child is not larger
than the node (`nR ≤ N`, resp. `nL ≤ N`) while the other child has at least
unit weight, then the CART gain moves by at most `12 * B^2 / N`.

The constant `12 = 8 + 4` comes from retaining *both* the linear term
(`2 * nR / N^2 * |mean gap| * |Δ| ≤ 8 * B^2 / N`) and the quadratic term
(`nR / (nL * N^2) * Δ^2 ≤ 4 * B^2 / N`).  No asymptotic statement is used.
-/

namespace BRTC.CART

/-- Bounded wobble of the CART gain when the *left* child's response sum is
shifted by `Δ`. -/
theorem cartGain_left_wobble_le
    (nL nR N sumL sumR Δ B : ℝ)
    (hnL : 1 ≤ nL) (hnR : 0 < nR) (hN : 0 < N)
    (hnRle : nR ≤ N)
    (hB : 0 ≤ B)
    (hmean : |sumL / nL - sumR / nR| ≤ 2 * B)
    (hΔ : |Δ| ≤ 2 * B) :
    |cartGainFromSums nL nR N (sumL + Δ) sumR
      - cartGainFromSums nL nR N sumL sumR|
    ≤ 12 * B^2 / N := by
  have hnL0 : (0 : ℝ) < nL := lt_of_lt_of_le zero_lt_one hnL
  have hNne : N ≠ 0 := hN.ne'
  have hnLne : nL ≠ 0 := hnL0.ne'
  have hbase := abs_cartGain_replace_left_le nL nR N sumL sumR Δ hnL0 hnR hN
  refine hbase.trans ?_
  have hdabs : (0 : ℝ) ≤ |Δ| := abs_nonneg _
  have hcoef1 : (0 : ℝ) ≤ 2 * nR / N ^ 2 := by positivity
  -- linear term
  have hlin : (2 * nR / N^2) * |sumL / nL - sumR / nR| * |Δ|
      ≤ (2 * nR / N^2) * (2 * B) * (2 * B) := by
    have h1 : (2 * nR / N^2) * |sumL / nL - sumR / nR| ≤ (2 * nR / N^2) * (2 * B) :=
      mul_le_mul_of_nonneg_left hmean hcoef1
    have h2 : (0 : ℝ) ≤ (2 * nR / N^2) * (2 * B) := by positivity
    calc (2 * nR / N^2) * |sumL / nL - sumR / nR| * |Δ|
        ≤ (2 * nR / N^2) * (2 * B) * |Δ| := mul_le_mul_of_nonneg_right h1 hdabs
      _ ≤ (2 * nR / N^2) * (2 * B) * (2 * B) := mul_le_mul_of_nonneg_left hΔ h2
  have hlin2 : (2 * nR / N^2) * (2 * B) * (2 * B) ≤ 8 * B^2 / N := by
    have e : (2 * nR / N^2) * (2 * B) * (2 * B) = (8 * B^2 * nR) / N^2 := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnRle)
      (by positivity : (0:ℝ) ≤ 8 * B^2 * N)]
  -- quadratic term
  have hsq : Δ^2 ≤ (2*B)^2 := by nlinarith [sq_abs Δ, abs_nonneg Δ]
  have hcoef2 : (0 : ℝ) ≤ nR / (nL * N^2) := by positivity
  have hquad : (nR / (nL * N^2)) * Δ^2 ≤ 4 * B^2 / N := by
    refine (mul_le_mul_of_nonneg_left hsq hcoef2).trans ?_
    have e : (nR / (nL * N^2)) * (2*B)^2 = (4 * B^2 * nR) / (nL * N^2) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnRle) (by positivity : (0:ℝ) ≤ 4 * B^2 * N),
      mul_nonneg (sub_nonneg.mpr hnL) (by positivity : (0:ℝ) ≤ 4 * B^2 * N^2)]
  have hsum : 8 * B^2 / N + 4 * B^2 / N = 12 * B^2 / N := by ring
  linarith [hlin.trans hlin2, hquad]

/-- Bounded wobble of the CART gain when the *right* child's response sum is
shifted by `Δ`. -/
theorem cartGain_right_wobble_le
    (nL nR N sumL sumR Δ B : ℝ)
    (hnL : 0 < nL) (hnR : 1 ≤ nR) (hN : 0 < N)
    (hnLle : nL ≤ N)
    (hB : 0 ≤ B)
    (hmean : |sumL / nL - sumR / nR| ≤ 2 * B)
    (hΔ : |Δ| ≤ 2 * B) :
    |cartGainFromSums nL nR N sumL (sumR + Δ)
      - cartGainFromSums nL nR N sumL sumR|
    ≤ 12 * B^2 / N := by
  have hnR0 : (0 : ℝ) < nR := lt_of_lt_of_le zero_lt_one hnR
  have hNne : N ≠ 0 := hN.ne'
  have hnRne : nR ≠ 0 := hnR0.ne'
  have hbase := abs_cartGain_replace_right_le nL nR N sumL sumR Δ hnL hnR0 hN
  refine hbase.trans ?_
  have hdabs : (0 : ℝ) ≤ |Δ| := abs_nonneg _
  have hcoef1 : (0 : ℝ) ≤ 2 * nL / N ^ 2 := by positivity
  have hlin : (2 * nL / N^2) * |sumL / nL - sumR / nR| * |Δ|
      ≤ (2 * nL / N^2) * (2 * B) * (2 * B) := by
    have h1 : (2 * nL / N^2) * |sumL / nL - sumR / nR| ≤ (2 * nL / N^2) * (2 * B) :=
      mul_le_mul_of_nonneg_left hmean hcoef1
    have h2 : (0 : ℝ) ≤ (2 * nL / N^2) * (2 * B) := by positivity
    calc (2 * nL / N^2) * |sumL / nL - sumR / nR| * |Δ|
        ≤ (2 * nL / N^2) * (2 * B) * |Δ| := mul_le_mul_of_nonneg_right h1 hdabs
      _ ≤ (2 * nL / N^2) * (2 * B) * (2 * B) := mul_le_mul_of_nonneg_left hΔ h2
  have hlin2 : (2 * nL / N^2) * (2 * B) * (2 * B) ≤ 8 * B^2 / N := by
    have e : (2 * nL / N^2) * (2 * B) * (2 * B) = (8 * B^2 * nL) / N^2 := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnLle)
      (by positivity : (0:ℝ) ≤ 8 * B^2 * N)]
  have hsq : Δ^2 ≤ (2*B)^2 := by nlinarith [sq_abs Δ, abs_nonneg Δ]
  have hcoef2 : (0 : ℝ) ≤ nL / (nR * N^2) := by positivity
  have hquad : (nL / (nR * N^2)) * Δ^2 ≤ 4 * B^2 / N := by
    refine (mul_le_mul_of_nonneg_left hsq hcoef2).trans ?_
    have e : (nL / (nR * N^2)) * (2*B)^2 = (4 * B^2 * nL) / (nR * N^2) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnLle) (by positivity : (0:ℝ) ≤ 4 * B^2 * N),
      mul_nonneg (sub_nonneg.mpr hnR) (by positivity : (0:ℝ) ≤ 4 * B^2 * N^2)]
  have hsum : 8 * B^2 / N + 4 * B^2 / N = 12 * B^2 / N := by ring
  linarith [hlin.trans hlin2, hquad]

#print axioms cartGain_left_wobble_le
#print axioms cartGain_right_wobble_le

end BRTC.CART

