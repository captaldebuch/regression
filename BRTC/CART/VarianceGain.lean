import Mathlib

/-!
# Two-group ANOVA identity for the CART squared-error criterion

This file records the purely algebraic identity relating the drop in the
squared-error criterion produced by a binary split to the squared difference of
the two child means.  No probability is involved.
-/

namespace BRTC.CART

/-- The two-child variance gain: `(nL nR / (nL + nR)^2) * (meanL - meanR)^2`. -/
noncomputable def twoChildGain
    (nL nR meanL meanR : ℝ) : ℝ :=
  (nL * nR / (nL + nR)^2) * (meanL - meanR)^2

/-- Two-group ANOVA identity: the weighted average of the squared child means
minus the square of the pooled mean equals `twoChildGain`. -/
theorem two_child_variance_reduction_identity
    (nL nR meanL meanR : ℝ)
    (hN : nL + nR ≠ 0) :
    (nL * meanL^2 + nR * meanR^2) / (nL + nR)
      - ((nL * meanL + nR * meanR) / (nL + nR))^2
    = twoChildGain nL nR meanL meanR := by
  unfold twoChildGain
  field_simp
  ring

#print axioms two_child_variance_reduction_identity

end BRTC.CART

