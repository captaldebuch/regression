import Mathlib
import BRTC.CART.CARTFiniteGridH2Closure

/-!
# A concrete three-bin CART stump

This module records the elementary population calculation used in the paper's
worked example.  There are three covariate bins of equal size `q`.  The two
candidate stump splits are `{1}|{2,3}` and `{1,2}|{3}`.  The regression means
are `(a,0,0)` and the noise is homoscedastic with variance `variance`.

For a split with child sizes `nL,nR`, total size `n`, child means `muL,muR`,
and independent homoscedastic noise, the expected normalized CART gain is

`(nL nR / n²) ((muL-muR)² + variance (1/nL+1/nR))`.

The noise contribution is the same for both candidates, while their signal
contributions differ by exactly `a²/6`.  This supplies the explicit unpinned
gap used with `pinnedMargin_of_unconditional_margin`.
-/

namespace BRTC.CART

/-- Expected normalized two-child CART gain in the homoscedastic fixed-design
calculation. -/
noncomputable def expectedStumpGain (nL nR n muL muR variance : ℝ) : ℝ :=
  nL * nR / n ^ 2 * ((muL - muR) ^ 2 + variance * (1 / nL + 1 / nR))

/-- In the equal-size three-bin model with means `(a,0,0)`, the population
score gap between `{1}|{2,3}` and `{1,2}|{3}` is exactly `a²/6`.  The
homoscedastic variance terms cancel. -/
theorem threeBinStump_expected_gap (q a variance : ℝ) (hq : q ≠ 0) :
    expectedStumpGain q (2 * q) (3 * q) a 0 variance
      - expectedStumpGain (2 * q) q (3 * q) (a / 2) 0 variance = a ^ 2 / 6 := by
  rw [expectedStumpGain, expectedStumpGain]
  field_simp
  ring

/-- The pinned gap `a²/6 - 48 B²/n` is positive under the displayed finite
sample condition. -/
theorem threeBinStump_pinned_gap_pos (n a B : ℝ)
    (hgap : 48 * B ^ 2 / n < a ^ 2 / 6) :
    0 < a ^ 2 / 6 - 48 * B ^ 2 / n := by
  linarith

#print axioms threeBinStump_expected_gap
#print axioms threeBinStump_pinned_gap_pos

end BRTC.CART
