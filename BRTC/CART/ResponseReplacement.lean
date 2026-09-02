import Mathlib

/-!
# Replacing a single labelled response

`replaceAt y j newValue` changes the response of the single index `j` and
leaves all other responses untouched.  Summing over a finite index set `S`,
the effect is exactly the shift `newValue - y j` when `j ∈ S`, and nothing at
all otherwise.

This is the concrete counterpart of the abstract shift `Δ` appearing in
`BRTC/CART/ScorePerturbation.lean`: replacing the response at a single
labelled sample shifts the restricted response sum of a node by
`Δ = newValue - y j` exactly when that sample belongs to the node.
-/

namespace BRTC.CART

/-- Replace the value of `y` at the index `j` by `newValue`. -/
def replaceAt
    {ι : Type*} [DecidableEq ι]
    (y : ι → ℝ) (j : ι) (newValue : ℝ) : ι → ℝ :=
  fun i => if i = j then newValue else y i

/-- The sum of the responses over the index set `S`. -/
def restrictedSum
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ S, y i

/-- Exact effect of a single response replacement on a restricted sum. -/
theorem restrictedSum_replaceAt
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (y : ι → ℝ) (j : ι) (newValue : ℝ) :
    restrictedSum S (replaceAt y j newValue)
    =
    restrictedSum S y
      + if j ∈ S then newValue - y j else 0 := by
  classical
  unfold restrictedSum replaceAt
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    rw [← Finset.add_sum_erase S _ hj, ← Finset.add_sum_erase S y hj]
    have hcongr : ∀ i ∈ S.erase j, (if i = j then newValue else y i) = y i := by
      intro i hi
      rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl hcongr, if_pos rfl]
    ring
  · rw [if_neg hj, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≠ j := by rintro rfl; exact hj hi
    rw [if_neg this]

/-- If the replaced index lies in `S`, the sum shifts by `newValue - y j`. -/
theorem restrictedSum_replaceAt_of_mem
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (y : ι → ℝ) (j : ι) (newValue : ℝ)
    (hj : j ∈ S) :
    restrictedSum S (replaceAt y j newValue)
      = restrictedSum S y + (newValue - y j) := by
  rw [restrictedSum_replaceAt, if_pos hj]

/-- If the replaced index lies outside `S`, the sum is unchanged. -/
theorem restrictedSum_replaceAt_of_not_mem
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (y : ι → ℝ) (j : ι) (newValue : ℝ)
    (hj : j ∉ S) :
    restrictedSum S (replaceAt y j newValue)
      = restrictedSum S y := by
  rw [restrictedSum_replaceAt, if_neg hj, add_zero]

#print axioms restrictedSum_replaceAt
#print axioms restrictedSum_replaceAt_of_mem
#print axioms restrictedSum_replaceAt_of_not_mem

end BRTC.CART

