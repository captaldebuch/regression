import Mathlib
import BRTC.CART.MassWeightedMargin
import BRTC.CART.ConnectionFamilyEnvelope
import BRTC.CART.H2RateAssembly

/-!
# From a mass-weighted path bound to an abstract connection envelope

Let `r_n` be a mass-weighted path bound of the form produced by
`BRTC.CART.r_mass_le`:

  `r_n = P(tail) + sup_replacements E[R(Y,Y')]`,
  `R(Y,Y') = Σ_v μ_X(A_v(Y)) 1{M_v(Y) ≤ 2 η_v(Y,Y')}`,

The first theorem below converts suitable leaf-change bounds into a connection
oscillation bound.  The later theorems assume a uniform coordinate oscillation
explicitly.  They do **not** yet identify the abstract connection family with
the nested conditional probabilities of SBV H2.1, and they do not bridge the
independent-query budget to the in-sample points `X_i,X_j`.

## The chain of constants (Task 4)

1. **one randomized tree, two query points.**  The realized connection
   indicator `1{leaf(X_i) = leaf(X_j)}` changes only if one of the two leaves
   changes, so the connection probability oscillates by at most `2 r_n`
   (`connection_osc_le_two_r`, a direct instance of
   `BRTC.CART.abs_connProb_change_le`).
2. **product step.**  The abstract functional
   `ψ_{i,j}(Y_i,Y_j)` averages the *product* of the two connection indicators;
   the product-change inequality gives oscillation at most `4 r_n`
   (`BRTC.CART.abs_connectionPairFunctional_change_le` with `r := r_n`).
3. **centering and squaring, maximum inside the expectation.**  Since
   `|ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}| ≤ sup osc ≤ 4 r_n` pointwise, and the maximum
   over the finite family of index pairs is taken pointwise in the common
   labelled configuration,

     `E[max_{i≠j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|²] ≤ (4 r_n)² = 16 r_n²`
   (`connectionFamilySqMax_le_sixteen`).

## The proposed constant `4` is false

The task proposed the envelope `≤ 4 r_n²`.  This is **not** what the derivation
gives, and it is false in general: `envelope_constant_four_is_false` exhibits a
three-point labelled configuration space and three index pairs.  Each of the
two factors has oscillation exactly `2 r`, as required by the envelope theorem,
and their product functionals satisfy

  `E[max_j |ψ_j − E ψ_j|²] = 49/576 > 1/16 = 4 r²`.

The reason the naive `4 r_n²` looks plausible is Popoviciu's inequality: for a
*single* pair, `Var(ψ) ≤ (osc/2)² = 4 r_n²`.  But a pointwise maximum inside
the expectation over a growing family is not controlled by any single
variance.  With `m` pairs supported
on disjoint configuration events one gets `16 r_n² (1 − 1/m)²`, which tends to
`16 r_n²`; so the constant `16` in `connectionFamilySqMax_le_sixteen` cannot be
improved beyond `16` by any argument using only the oscillation bound.
-/

namespace BRTC.CART

open MeasureTheory Filter Topology

section OneTree

variable {X node : Type*}

open scoped Classical in
/-- **Step 1: one randomized tree, two query points.**  If each of the two
query points changes leaf with probability at most `r`, then the connection
probability of a single randomized tree oscillates by at most `2 r`.  `r` is
the mass-weighted path bound `r_n`. -/
theorem connection_osc_le_two_r
    {U : Type*} [Fintype U] (p : U → ℝ) (hp : ∀ u, 0 ≤ p u)
    (La Lb : U → X → node) (x y : X) (r : ℝ)
    (hx : (∑ u, p u * if La u x ≠ Lb u x then (1:ℝ) else 0) ≤ r)
    (hy : (∑ u, p u * if La u y ≠ Lb u y then (1:ℝ) else 0) ≤ r) :
    |(∑ u, p u * if La u x = La u y then (1:ℝ) else 0)
        - (∑ u, p u * if Lb u x = Lb u y then (1:ℝ) else 0)| ≤ 2 * r :=
  abs_connProb_change_le p hp La Lb x y r hx hy

end OneTree

section Envelope

variable {α J U : Type*} [MeasurableSpace α] [Fintype U]

/-- **Steps 2–3: an abstract connection-family envelope.**

If, for every index pair and every pair of labelled configurations, each of the
two randomized connection coordinates oscillates by at most `2 r` (which is
what `connection_osc_le_two_r` provides from a uniform mass-weighted path bound
`r = r_n`), then

  `E[max_j |F_j-EF_j|²] ≤ 16 r²`,

with the maximum inside the expectation and all pairs evaluated at the same
labelled configuration. -/
theorem connectionFamilySqMax_le_sixteen
    (κ : Measure α) [IsProbabilityMeasure κ]
    (q : U → ℝ) (z₁ z₂ : J → α → U → ℝ)
    (Jset : Finset J) (hJ : Jset.Nonempty) (r : ℝ) (hr : 0 ≤ r)
    (hmeas : ∀ j ∈ Jset, Measurable (connectionPairFunctional q z₁ z₂ j))
    (hint : ∀ j ∈ Jset, Integrable (connectionPairFunctional q z₁ z₂ j) κ)
    (hq : ∀ u, 0 ≤ q u) (hqsum : ∑ u, q u = 1)
    (hz₁ : ∀ j a u, z₁ j a u ∈ Set.Icc (0:ℝ) 1)
    (hz₂ : ∀ j a u, z₂ j a u ∈ Set.Icc (0:ℝ) 1)
    (hosc₁ : ∀ j a b u, |z₁ j a u - z₁ j b u| ≤ 2 * r)
    (hosc₂ : ∀ j a b u, |z₂ j a u - z₂ j b u| ≤ 2 * r) :
    connectionFamilySqMax κ q z₁ z₂ Jset hJ ≤ 16 * r ^ 2 := by
  have hoscpsi : ∀ j ∈ Jset, ∀ a b,
      |connectionPairFunctional q z₁ z₂ j a - connectionPairFunctional q z₁ z₂ j b| ≤ 4 * r := by
    intro j _ a b
    exact abs_connectionPairFunctional_change_le q z₁ z₂ j r hq hqsum
      (fun a u => hz₁ j a u) (fun a u => hz₂ j a u)
      (fun a b u => hosc₁ j a b u) (fun a b u => hosc₂ j a b u) a b
  exact connectionFamilySqMax_le κ q z₁ z₂ Jset hJ r hr hmeas hint hoscpsi

end Envelope

section ConstantFalsification

/-- **The proposed envelope constant `4` is false.**

Three indices, three equally likely configurations, and two `[0,1]`-valued
factors that equal `1` on the matching state and `3/4` otherwise.  With
`r = 1/8`, each factor has oscillation exactly `2 r`.  Their product is `1` on
the matching state and `9/16` otherwise, and

  `E[max_j |ψ_j − E ψ_j|²] = 49/576 > 1/16 = 4 r²`.

The maximum over the three indices is taken pointwise in the configuration
`a`.  Hence no bound of the form `E[max …] ≤ 4 r²` follows even from the
factorwise oscillation hypotheses of `connectionFamilySqMax_le_sixteen`; the
valid universal constant produced by the derivation is `16`
(`connectionFamilySqMax_le_sixteen`). -/
theorem envelope_constant_four_is_false :
    ∃ (z₁ z₂ f : Fin 3 → Fin 3 → ℝ) (m : Fin 3 → ℝ) (r : ℝ),
      0 < r ∧
      (∀ j a, z₁ j a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j a, z₂ j a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j a, f j a = z₁ j a * z₂ j a) ∧
      (∀ j a, f j a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, m j = (∑ b, f j b) / 3) ∧
      (∀ j a b, |z₁ j a - z₁ j b| ≤ 2 * r) ∧
      (∀ j a b, |z₂ j a - z₂ j b| ≤ 2 * r) ∧
      4 * r ^ 2 <
        (∑ a, (max (max |f 0 a - m 0| |f 1 a - m 1|) |f 2 a - m 2|) ^ 2) / 3 := by
  let z : Fin 3 → Fin 3 → ℝ := fun j a => if j.val = a.val then 1 else 3 / 4
  refine ⟨z, z, fun j a => z j a * z j a, fun _ => 17 / 24, 1 / 8,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a
    fin_cases j <;> fin_cases a <;> norm_num [z]
  · intro j a
    fin_cases j <;> fin_cases a <;> norm_num [z]
  · intro j a; rfl
  · intro j a
    fin_cases j <;> fin_cases a <;> norm_num [z]
  · intro j; fin_cases j <;> norm_num [z, Fin.sum_univ_three]
  · intro j a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num [z]
  · intro j a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num [z]
  · rw [Fin.sum_univ_three]
    norm_num [z]

end ConstantFalsification

section Rate

/-- **Weighted-rate assembly from a squared envelope.**

If for every `n` a nonnegative quantity obeys `E n ≤ 16 r_n²`, and if

  `(log a_n)^(2p−2) (log n)² r_n² → 0`,

then the same prefactor times `E n` tends to zero.  This is pure asymptotic
bookkeeping; `E` is not identified with H2.1 here. -/
theorem weighted_prefactor_rate_from_budget_envelope
    (p : ℕ) (a : ℕ → ℕ) (r E : ℕ → ℝ)
    (hE : ∀ n, 0 ≤ E n)
    (hbound : ∀ n, E n ≤ 16 * (r n) ^ 2)
    (hrate : Tendsto (fun n =>
        (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2 * (r n) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2 * E n) atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun n =>
    (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2
  have hupper : ∀ n, L n * E n ≤ 16 * (L n * (r n) ^ 2) := by
    intro n
    have h := mul_le_mul_of_nonneg_left (hbound n) (sbv_prefactor_nonneg p a n)
    dsimp [L]
    nlinarith [h]
  have hlim : Tendsto (fun n => 16 * (L n * (r n) ^ 2)) atTop (𝓝 0) := by
    simpa [L] using hrate.const_mul (16 : ℝ)
  exact squeeze_zero
    (fun n => mul_nonneg (sbv_prefactor_nonneg p a n) (hE n)) hupper hlim

end Rate

section Capstone

variable {alpha J U : Type*} [MeasurableSpace alpha] [Fintype U]

/-- **Abstract connection-family rate from uniform oscillation.**

Complete hypothesis list.

* `κ n` is the law of a common configuration at sample size `n`;
  every index pair `j ∈ Jset n` is evaluated at the *same* configuration, and
  the maximum over pairs is taken pointwise inside the expectation
  (`BRTC.CART.connectionFamilySqMax`).
* `z₁ n j`, `z₂ n j` are abstract connection coordinates valued in `[0,1]`.
* `hosc₁`, `hosc₂`: for every index and every two configurations, each
  coordinate moves by at most `2 r n`.  These are explicit hypotheses.  The
  current library does not yet derive them from the mass-weighted path bound
  for the in-sample points used by SBV;

    `r_n = P(tail_n) + sup_replacements E[R_n(Y,Y')]`,
    `R_n(Y,Y') = Σ_v μ_X(A_v(Y)) 1{M_v(Y) ≤ 2 η_v(Y,Y')}`,

* `hrate`: `(log a_n)^(2p−2) (log n)² r_n² → 0`.

Conclusion: the logarithmically weighted abstract squared-maximum quantity
tends to zero.  Instantiating this statement as SBV H2.1 remains an open
conditioning and in-sample-coupling step. -/
theorem connection_family_rate_from_uniform_oscillation
    (p : ℕ) (a : ℕ → ℕ)
    (κ : ℕ → Measure alpha) [∀ n, IsProbabilityMeasure (κ n)]
    (q : U → ℝ) (z₁ z₂ : ℕ → J → alpha → U → ℝ)
    (Jset : ℕ → Finset J) (hJ : ∀ n, (Jset n).Nonempty)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hq : ∀ u, 0 ≤ q u) (hqsum : ∑ u, q u = 1)
    (hmeas : ∀ n, ∀ j ∈ Jset n, Measurable (connectionPairFunctional q (z₁ n) (z₂ n) j))
    (hint : ∀ n, ∀ j ∈ Jset n, Integrable (connectionPairFunctional q (z₁ n) (z₂ n) j) (κ n))
    (hz₁ : ∀ n j b u, z₁ n j b u ∈ Set.Icc (0:ℝ) 1)
    (hz₂ : ∀ n j b u, z₂ n j b u ∈ Set.Icc (0:ℝ) 1)
    (hosc₁ : ∀ n j b c u, |z₁ n j b u - z₁ n j c u| ≤ 2 * r n)
    (hosc₂ : ∀ n j b c u, |z₂ n j b u - z₂ n j c u| ≤ 2 * r n)
    (hrate : Tendsto (fun n =>
        (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2 * (r n) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (Real.log (a n : ℝ)) ^ (2 * p - 2) * (Real.log (n : ℝ)) ^ 2
        * connectionFamilySqMax (κ n) q (z₁ n) (z₂ n) (Jset n) (hJ n)) atTop (𝓝 0) := by
  have hE : ∀ n, 0 ≤ connectionFamilySqMax (κ n) q (z₁ n) (z₂ n) (Jset n) (hJ n) := by
    intro n
    exact integral_nonneg fun _ => sq_nonneg _
  have hbound : ∀ n, connectionFamilySqMax (κ n) q (z₁ n) (z₂ n) (Jset n) (hJ n)
      ≤ 16 * (r n) ^ 2 := by
    intro n
    exact connectionFamilySqMax_le_sixteen (κ n) q (z₁ n) (z₂ n) (Jset n) (hJ n) (r n) (hr n)
      (hmeas n) (hint n) hq hqsum (hz₁ n) (hz₂ n) (hosc₁ n) (hosc₂ n)
  exact weighted_prefactor_rate_from_budget_envelope p a r
    (fun n => connectionFamilySqMax (κ n) q (z₁ n) (z₂ n) (Jset n) (hJ n)) hE hbound hrate

end Capstone

#print axioms connection_osc_le_two_r
#print axioms connectionFamilySqMax_le_sixteen
#print axioms envelope_constant_four_is_false
#print axioms weighted_prefactor_rate_from_budget_envelope
#print axioms connection_family_rate_from_uniform_oscillation

end BRTC.CART
