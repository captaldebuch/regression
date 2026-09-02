import VerifiedStone

/-!
# BRTC finite averaging kernel

These theorems formalise deterministic finite ingredients used when reading
the 2015 forest-consistency proof as a weighted-average decomposition. They are
auxiliary lemmas, not formal statements of the paper's asymptotic probabilistic
theorems.
-/

namespace BRTC

open scoped BigOperators
open VerifiedStone

/-- Exact finite decomposition of prediction error into signal approximation
and weighted noise. This is an auxiliary analogue of the estimation / 
approximation split used in the reviewed 2015 proof. -/
theorem weighted_error_decomposition {ι : Type*} [Fintype ι]
    (w signal noise : ι → ℝ) (target : ℝ) :
    weightedPredictor w (fun i ↦ signal i + noise i) - target =
      (weightedPredictor w signal - target) + weightedPredictor w noise := by
  simp only [weightedPredictor]
  calc
    (∑ i, w i * (signal i + noise i)) - target =
        ((∑ i, w i * signal i) + ∑ i, w i * noise i) - target := by
          congr 1
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ((∑ i, w i * signal i) - target) + ∑ i, w i * noise i := by ring

/-- A convex local average inherits any common oscillation bound around the
query target. This is the deterministic finite core behind using small signal
variation in the selected cell to control approximation error. -/
theorem abs_weighted_bias_le_oscillation {ι : Type*} [Fintype ι]
    (w signal : ι → ℝ) (target δ : ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hlocal : ∀ i, |signal i - target| ≤ δ) :
    |weightedPredictor w signal - target| ≤ δ := by
  have hidentity :
      weightedPredictor w signal - target =
        ∑ i, w i * (signal i - target) := by
    simp only [weightedPredictor]
    calc
      (∑ i, w i * signal i) - target =
          (∑ i, w i * signal i) - ∑ i, w i * target := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
      _ = ∑ i, (w i * signal i - w i * target) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ i, w i * (signal i - target) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
  rw [hidentity]
  calc
    |∑ i, w i * (signal i - target)| ≤
        ∑ i, |w i * (signal i - target)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw_nonneg i)]
      exact mul_le_mul_of_nonneg_left (hlocal i) (hw_nonneg i)
    _ = δ := by
      rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Uniform weights on a nonempty finite leaf sum to one. -/
theorem sum_uniform_leaf_weights (k : ℕ) (hk : 0 < k) :
    (∑ _i : Fin k, (k : ℝ)⁻¹) = 1 := by
  simp [hk.ne']

/-- Uniform weights on a leaf of size `k` have squared mass `1/k`, the finite
identity underlying the effective-local-sample-size interpretation. -/
theorem sum_sq_uniform_leaf_weights (k : ℕ) (hk : 0 < k) :
    (∑ _i : Fin k, ((k : ℝ)⁻¹) ^ 2) = (k : ℝ)⁻¹ := by
  have hk_real : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end BRTC
