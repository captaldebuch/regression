import Mathlib
import BRTC.CART.ConnectionCoupling
import BRTC.CART.FiniteConditioningBridge

/-!
# Finite conditioning of a connection functional

We combine the product-change inequality of `BRTC/CART/ConnectionCoupling.lean`
with the centering bound of `BRTC/CART/FiniteConditioningBridge.lean`.

Interpretation: `α` indexes the possible conditioned response pairs and `υ`
indexes the remaining labels together with the tree randomization.  For each
`a : α`, the conditional connection functional is

  `G a = ∑ u, q u * (z₁ a u * z₂ a u)`,

and the coupling hypothesis says that any two conditioned values `a`, `b` give
`q`-averaged coordinatewise changes summing to at most `δ`.  The conclusion
bounds the `p`-weighted second moment of the centered functional by `δ^2`.

**This is a finite, purely deterministic analogue of the H2.1 conditioning
mechanism; it is not H2.1 itself.**  No Gaussian structure, no conditional
expectation, and no probabilistic independence is used or claimed.
-/

namespace BRTC.CART

/-- Finite analogue of the H2.1 conditioning mechanism: under a `δ`-coupling of
the conditioned coordinates, the `p`-weighted second moment of the centered
conditional connection functional is at most `δ^2`.

This is a finite analogue only, not H2.1 itself.  The hypothesis `hq1`
(normalisation of `q`) is kept as requested even though the proof does not
need it. -/
theorem finite_connection_conditioning_second_moment_le
    {α υ : Type*} [Fintype α] [Fintype υ]
    (p : α → ℝ) (q : υ → ℝ)
    (z₁ z₂ : α → υ → ℝ) (δ : ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ u, 0 ≤ q u) (hq1 : ∑ u, q u = 1)
    (hδ : 0 ≤ δ)
    (hz₁ : ∀ a u, z₁ a u ∈ Set.Icc (0 : ℝ) 1)
    (hz₂ : ∀ a u, z₂ a u ∈ Set.Icc (0 : ℝ) 1)
    (hcoupling : ∀ a b,
      (∑ u, q u *
        (|z₁ a u - z₁ b u| + |z₂ a u - z₂ b u|)) ≤ δ) :
    (∑ a, p a *
      ((∑ u, q u * (z₁ a u * z₂ a u))
        - ∑ b, p b *
          (∑ u, q u * (z₁ b u * z₂ b u)))^2)
    ≤ δ^2 := by
  -- The conditional connection functional.
  set G : α → ℝ := fun a => ∑ u, q u * (z₁ a u * z₂ a u) with hG
  -- Step 1: the product-change inequality controls the oscillation of `G`.
  have hosc : ∀ a b, |G a - G b| ≤ δ := by
    intro a b
    refine le_trans ?_ (hcoupling a b)
    exact abs_weighted_connection_change_le q (z₁ a) (z₁ b) (z₂ a) (z₂ b)
      hq0 (fun u => hz₁ a u) (fun u => hz₁ b u) (fun u => hz₂ a u) (fun u => hz₂ b u)
  -- Step 2: center via the finite conditioning bridge, using a one-point
  -- auxiliary index type for the (already averaged) second coordinate.
  have hbridge :=
    conditional_centered_second_moment_le (υ := Unit) p (fun _ => (1 : ℝ))
      (fun a _ => G a) δ hp0 hp1 (fun _ => zero_le_one) (by simp) hδ
      (fun a b _ => hosc a b)
  simpa using hbridge

#print axioms finite_connection_conditioning_second_moment_le

end BRTC.CART

