import Mathlib

/-!
# Finite conditioning bridge

Deterministic finite-sum analogues of the conditioning step: the pairwise form
of a finite weighted variance, and bounds on centered conditional averages
under a uniform oscillation hypothesis.  These are finite analogues only; no
Gaussian conditional-expectation statement is claimed.
-/

namespace BRTC.CART

/-- A finite weighted variance equals one half of the weighted pairwise sum of
squared differences. -/
theorem finite_weighted_variance_eq_pairwise
    {α : Type*} [Fintype α]
    (p h : α → ℝ)
    (hp : ∑ a, p a = 1) :
    (∑ a, p a * (h a - ∑ b, p b * h b)^2)
    =
    (1 / 2 : ℝ) *
      ∑ a, ∑ b, p a * p b * (h a - h b)^2 := by
  have hleft : (∑ a, p a * (h a - ∑ b, p b * h b)^2)
      = (∑ a, p a * (h a)^2) - (∑ b, p b * h b)^2 := by
    have e1 : (∑ a, p a * (h a - ∑ b, p b * h b)^2)
        = ∑ a, (p a * (h a)^2 - 2 * (∑ b, p b * h b) * (p a * h a)
            + (∑ b, p b * h b)^2 * p a) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp]
    ring
  have hright : (∑ a, ∑ b, p a * p b * (h a - h b)^2)
      = 2 * ((∑ a, p a * (h a)^2) - (∑ b, p b * h b)^2) := by
    have hinner : ∀ a, (∑ b, p a * p b * (h a - h b)^2)
        = p a * (h a)^2 - (p a * h a) * (2 * (∑ b, p b * h b))
          + p a * (∑ b, p b * (h b)^2) := by
      intro a
      have e2 : (∑ b, p a * p b * (h a - h b)^2)
          = ∑ b, (p a * (h a)^2 * p b - 2 * (p a * h a) * (p b * h b)
              + p a * (p b * (h b)^2)) :=
        Finset.sum_congr rfl fun b _ => by ring
      rw [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hp]
      ring
    have e3 : (∑ a, ∑ b, p a * p b * (h a - h b)^2)
        = ∑ a, (p a * (h a)^2 - (p a * h a) * (2 * (∑ b, p b * h b))
          + p a * (∑ b, p b * (h b)^2)) :=
      Finset.sum_congr rfl fun a _ => hinner a
    rw [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hp]
    ring
  rw [hleft, hright]
  ring

/-- Under a uniform oscillation bound `δ` on `g` in its first argument, every
conditional average is within `δ` of the `p`-average of the conditional
averages.

The hypothesis `0 ≤ δ` is kept as requested but is not needed: it already
follows from `hosc`. -/
theorem conditional_centering_le_of_uniform_oscillation
    {α υ : Type*} [Fintype α] [Fintype υ]
    (p : α → ℝ) (q : υ → ℝ) (g : α → υ → ℝ) (δ : ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ u, 0 ≤ q u) (hq1 : ∑ u, q u = 1)
    (hδ : 0 ≤ δ)
    (hosc : ∀ a b u, |g a u - g b u| ≤ δ) :
    ∀ a,
      |(∑ u, q u * g a u)
        - ∑ b, p b * (∑ u, q u * g b u)| ≤ δ := by
  intro a
  have hpair : ∀ b, |(∑ u, q u * g a u) - (∑ u, q u * g b u)| ≤ δ := by
    intro b
    have hdiff : (∑ u, q u * g a u) - (∑ u, q u * g b u)
        = ∑ u, q u * (g a u - g b u) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ u ∈ Finset.univ, |q u * (g a u - g b u)| ≤ q u * δ := by
      intro u _
      rw [abs_mul, abs_of_nonneg (hq0 u)]
      exact mul_le_mul_of_nonneg_left (hosc a b u) (hq0 u)
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_mul, hq1, one_mul]
  have hrewrite : (∑ u, q u * g a u) - ∑ b, p b * (∑ u, q u * g b u)
      = ∑ b, p b * ((∑ u, q u * g a u) - (∑ u, q u * g b u)) := by
    have : (∑ b, p b * ((∑ u, q u * g a u) - (∑ u, q u * g b u)))
        = (∑ b, p b) * (∑ u, q u * g a u) - ∑ b, p b * (∑ u, q u * g b u) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hp1, one_mul]
  rw [hrewrite]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ b ∈ Finset.univ,
      |p b * ((∑ u, q u * g a u) - (∑ u, q u * g b u))| ≤ p b * δ := by
    intro b _
    rw [abs_mul, abs_of_nonneg (hp0 b)]
    exact mul_le_mul_of_nonneg_left (hpair b) (hp0 b)
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.sum_mul, hp1, one_mul]

/-- The `p`-weighted second moment of the centered conditional averages is at
most `δ^2`. -/
theorem conditional_centered_second_moment_le
    {α υ : Type*} [Fintype α] [Fintype υ]
    (p : α → ℝ) (q : υ → ℝ) (g : α → υ → ℝ) (δ : ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ u, 0 ≤ q u) (hq1 : ∑ u, q u = 1)
    (hδ : 0 ≤ δ)
    (hosc : ∀ a b u, |g a u - g b u| ≤ δ) :
    (∑ a, p a *
      ((∑ u, q u * g a u)
        - ∑ b, p b * (∑ u, q u * g b u))^2)
    ≤ δ^2 := by
  have hbound := conditional_centering_le_of_uniform_oscillation p q g δ hp0 hp1 hq0 hq1 hδ hosc
  have hstep : ∀ a ∈ Finset.univ,
      p a * ((∑ u, q u * g a u) - ∑ b, p b * (∑ u, q u * g b u))^2 ≤ p a * δ^2 := by
    intro a _
    refine mul_le_mul_of_nonneg_left ?_ (hp0 a)
    have := hbound a
    nlinarith [abs_nonneg ((∑ u, q u * g a u) - ∑ b, p b * (∑ u, q u * g b u)),
      sq_abs ((∑ u, q u * g a u) - ∑ b, p b * (∑ u, q u * g b u))]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_mul, hp1, one_mul]

#print axioms finite_weighted_variance_eq_pairwise
#print axioms conditional_centering_le_of_uniform_oscillation
#print axioms conditional_centered_second_moment_le

end BRTC.CART

