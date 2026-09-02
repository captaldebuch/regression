import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic
import BRTC.CART.FinitePairMaximum
import BRTC.CART.PathFailureDecomposition

/-!
# Asymptotic assembly of the H2.1 rate

This module performs only the final rate bookkeeping.  Given

* a nonnegative logarithmic prefactor `L n`,
* a nonnegative uniform response-pair connection-instability bound `ρ n`,
* a nonnegative expected squared maximum centered connection probability `E n`,

together with the envelope `E n ≤ 4 * (ρ n)^2` (which is what the preceding
bridge modules produce) and the assumption `L n * (ρ n)^2 → 0`, we conclude
`L n * E n → 0`.

**Scope.**  The hypotheses are deliberately left visible: nothing here asserts
that actual CART satisfies the required bound on `ρ n`.  The missing
anti-concentration estimate is *not* proved, and no claim about it is made.
-/

namespace BRTC.CART

open Filter Topology

/-- **Asymptotic assembly step.**

If `E n ≤ 4 * (ρ n)^2` for all `n` and `L n * (ρ n)^2 → 0`, then
`L n * E n → 0`.

The nonnegativity hypothesis `hrho` on `ρ` is kept as requested; the proof does
not need it (the envelope hypothesis and `0 ≤ L` already suffice). -/
theorem h2_rate_of_uniform_connection_instability
    (L rho E : ℕ → ℝ)
    (hL : ∀ n, 0 ≤ L n)
    (hrho : ∀ n, 0 ≤ rho n)
    (hE : ∀ n, 0 ≤ E n)
    (hbound : ∀ n, E n ≤ 4 * (rho n) ^ 2)
    (hrate : Tendsto (fun n => L n * (rho n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => L n * E n) atTop (𝓝 0) := by
  have hupper : ∀ n, L n * E n ≤ 4 * (L n * (rho n) ^ 2) := by
    intro n
    have := mul_le_mul_of_nonneg_left (hbound n) (hL n)
    nlinarith [this]
  have hlim : Tendsto (fun n => 4 * (L n * (rho n) ^ 2)) atTop (𝓝 0) := by
    have := hrate.const_mul (4 : ℝ)
    simpa using this
  exact squeeze_zero (fun n => mul_nonneg (hL n) (hE n)) hupper hlim

/-- The SBV logarithmic prefactor
`L n = (log (a n))^(2p-2) * (log n)^2` is nonnegative.

The exponent `2 * p - 2` is natural-number subtraction; it is even for every
`p : ℕ` (for `p = 0` and `p = 1` it is `0`), which is what makes the first
factor nonnegative regardless of the sign of the logarithm. -/
theorem sbv_prefactor_nonneg (p : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    0 ≤ (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2 := by
  have heven : Even (2 * p - 2) := ⟨p - 1, by omega⟩
  exact mul_nonneg (heven.pow_nonneg _) (sq_nonneg _)

/-- **Corollary with the exact SBV prefactor.**

With `L n = (Real.log (a n))^(2 * p - 2) * (Real.log n)^2` (natural-number
exponent convention, so `2 * p - 2` is truncated subtraction), the same
conclusion holds.  The hypothesis `E n ≤ 4 * (ρ n)^2` and the rate hypothesis
on `ρ` remain assumptions. -/
theorem h2_rate_sbv_prefactor
    (p : ℕ) (a : ℕ → ℕ) (rho E : ℕ → ℝ)
    (hrho : ∀ n, 0 ≤ rho n)
    (hE : ∀ n, 0 ≤ E n)
    (hbound : ∀ n, E n ≤ 4 * (rho n) ^ 2)
    (hrate : Tendsto
      (fun n => (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2
        * (rho n) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun n => (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2
        * E n) atTop (𝓝 0) :=
  h2_rate_of_uniform_connection_instability
    (fun n => (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2)
    rho E (sbv_prefactor_nonneg p a) hrho hE hbound hrate

#print axioms h2_rate_of_uniform_connection_instability
#print axioms h2_rate_sbv_prefactor

end BRTC.CART

