import Mathlib

/-!
# A one-way coupling inequality for products of `[0,1]`-valued quantities

The change in a product of two `[0,1]`-valued coordinates is controlled by the
sum of the changes of the coordinates, and this passes to nonnegatively
weighted finite sums.  These are inequalities only: no equality with an overlap
coefficient or with any structural hypothesis is claimed.
-/

namespace BRTC.CART

/-- For `[0,1]`-valued quantities, the change of a product is at most the sum of
the coordinatewise changes.

All four range hypotheses are kept as requested; the proof only uses the
bounds on `z₂` and `z₁'` (the splitting
`z₁z₂ - z₁'z₂' = z₂(z₁-z₁') + z₁'(z₂-z₂')` needs no more). -/
theorem abs_product_change_le_coordinate_changes
    (z₁ z₁' z₂ z₂' : ℝ)
    (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1)
    (hz₁' : z₁' ∈ Set.Icc (0 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1)
    (hz₂' : z₂' ∈ Set.Icc (0 : ℝ) 1) :
    |z₁ * z₂ - z₁' * z₂'|
      ≤ |z₁ - z₁'| + |z₂ - z₂'| := by
  have h1'a : 0 ≤ z₁' := hz₁'.1
  have h1'b : z₁' ≤ 1 := hz₁'.2
  have h2a : 0 ≤ z₂ := hz₂.1
  have h2b : z₂ ≤ 1 := hz₂.2
  have hsplit : z₁ * z₂ - z₁' * z₂' = z₂ * (z₁ - z₁') + z₁' * (z₂ - z₂') := by ring
  calc |z₁ * z₂ - z₁' * z₂'|
      = |z₂ * (z₁ - z₁') + z₁' * (z₂ - z₂')| := by rw [hsplit]
    _ ≤ |z₂ * (z₁ - z₁')| + |z₁' * (z₂ - z₂')| := abs_add_le _ _
    _ = |z₂| * |z₁ - z₁'| + |z₁'| * |z₂ - z₂'| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |z₁ - z₁'| + 1 * |z₂ - z₂'| := by
        have e1 : |z₂| ≤ 1 := by rw [abs_of_nonneg h2a]; exact h2b
        have e2 : |z₁'| ≤ 1 := by rw [abs_of_nonneg h1'a]; exact h1'b
        have := abs_nonneg (z₁ - z₁')
        have := abs_nonneg (z₂ - z₂')
        nlinarith
    _ = |z₁ - z₁'| + |z₂ - z₂'| := by ring

/-- Weighted finite version of the coupling inequality. -/
theorem abs_weighted_connection_change_le
    {ω : Type*} [Fintype ω]
    (q z₁ z₁' z₂ z₂' : ω → ℝ)
    (hq : ∀ u, 0 ≤ q u)
    (hz₁ : ∀ u, z₁ u ∈ Set.Icc (0 : ℝ) 1)
    (hz₁' : ∀ u, z₁' u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂ : ∀ u, z₂ u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂' : ∀ u, z₂' u ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ u, q u * (z₁ u * z₂ u))
       - ∑ u, q u * (z₁' u * z₂' u)|
    ≤ ∑ u, q u *
        (|z₁ u - z₁' u| + |z₂ u - z₂' u|) := by
  have hsub : (∑ u, q u * (z₁ u * z₂ u)) - ∑ u, q u * (z₁' u * z₂' u)
      = ∑ u, q u * (z₁ u * z₂ u - z₁' u * z₂' u) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul, abs_of_nonneg (hq u)]
  exact mul_le_mul_of_nonneg_left
    (abs_product_change_le_coordinate_changes _ _ _ _ (hz₁ u) (hz₁' u) (hz₂ u) (hz₂' u))
    (hq u)

#print axioms abs_product_change_le_coordinate_changes
#print axioms abs_weighted_connection_change_le

end BRTC.CART

