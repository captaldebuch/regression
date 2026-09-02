import Mathlib
import BRTC.CART.ConnectionCoupling
import BRTC.CART.FinitePairMaximum

/-!
# An abstract finite-family connection envelope

This module isolates the algebraic shape that occurs in the
Scornet--Biau--Vert connection argument: a product of two `[0,1]`-valued
coordinates, centering, a finite maximum taken pointwise, and an outer
expectation.  It deliberately does **not** identify these objects with the
conditional probabilities in SBV H2.1.  That identification still requires a
nested conditional-probability construction indexed by the common covariates,
subsampling variables and the response pair `(Y_i,Y_j)`.

The order of the operations in this abstract envelope is preserved:

* the outer space `α` carries the **common labelled configuration**; every
  index pair `j ∈ Jset` is evaluated at the *same* point `a : α`
  (`connectionPairFunctional j a`), so different pairs are not modelled as unrelated copies;
* the maximum over pairs is taken **pointwise in `a`** (`maxAbsCentered`, a
  `Finset.sup'`), i.e. inside the expectation;
* the centering constants are the means `ψ_{i,j} = ∫ connectionPairFunctional j`.

## What this module proves

1. `abs_connection_indicator_change_le` — the realized connection indicator of
   two query points changes only if one of the two leaf memberships changes.
   This is the bridge between *leaf* stability and *connection* stability, and
   it costs a factor `2` (two query points).
2. `abs_connProb_change_le` — averaging over the tree randomization: if each of
   the two query points changes leaf with probability at most `r`, the
   conditional connection probability of a single randomized tree moves by at
   most `2 r`.
3. `abs_connectionPairFunctional_change_le` — the functional contains a
   product of two `[0,1]` coordinates; by the product-change inequality
   (`abs_weighted_connection_change_le`) its oscillation is at most `4 r`.
4. `connectionFamilySqMax_le` — the finite-family envelope
   `E[max_{i≠j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|²] ≤ (4 r)² = 16 r²`,
   with the maximum inside the expectation.

The theorems below are reusable once a concrete model supplies the coordinate
oscillation hypotheses.  They do not themselves derive those hypotheses from
the mass-weighted budget, nor do they model the in-sample query points of SBV.
-/

namespace BRTC.CART

open MeasureTheory

section Indicators

variable {X node : Type*}

open scoped Classical in
/-- **Connection indicators change only through leaf changes.**

For two query points `x, y` and two leaf assignments `L`, `L'`, the connection
indicator `1{L x = L y}` differs from `1{L' x = L' y}` only if `L x ≠ L' x` or
`L y ≠ L' y`.  This is where the factor `2` of the connection functional comes
from: a *pair* of query points is involved. -/
theorem abs_connection_indicator_change_le (L L' : X → node) (x y : X) :
    |(if L x = L y then (1:ℝ) else 0) - (if L' x = L' y then (1:ℝ) else 0)|
      ≤ (if L x ≠ L' x then (1:ℝ) else 0) + (if L y ≠ L' y then (1:ℝ) else 0) := by
  have hnn1 : (0:ℝ) ≤ if L x ≠ L' x then (1:ℝ) else 0 := by split <;> norm_num
  have hnn2 : (0:ℝ) ≤ if L y ≠ L' y then (1:ℝ) else 0 := by split <;> norm_num
  by_cases h : L x = L' x ∧ L y = L' y
  · obtain ⟨h1, h2⟩ := h
    have heq : (if L x = L y then (1:ℝ) else 0) = (if L' x = L' y then (1:ℝ) else 0) := by
      rw [h1, h2]
    rw [heq, sub_self, abs_zero]
    linarith
  · have hL : |(if L x = L y then (1:ℝ) else 0)
        - (if L' x = L' y then (1:ℝ) else 0)| ≤ 1 := by
      rw [abs_le]
      constructor <;> (split <;> split <;> norm_num)
    have hR : (1:ℝ) ≤ (if L x ≠ L' x then (1:ℝ) else 0)
        + (if L y ≠ L' y then (1:ℝ) else 0) := by
      rcases not_and_or.mp h with h1 | h1
      · rw [if_pos h1]; linarith
      · rw [if_pos h1]; linarith
    linarith

open scoped Classical in
/-- **Averaging over the tree randomization.**

If, for each of the two query points, the `p`-probability that its leaf changes
is at most `r`, then the connection probability of one randomized tree moves by
at most `2 r`. -/
theorem abs_connProb_change_le
    {U : Type*} [Fintype U] (p : U → ℝ) (hp : ∀ u, 0 ≤ p u)
    (La Lb : U → X → node) (x y : X) (r : ℝ)
    (hx : (∑ u, p u * if La u x ≠ Lb u x then (1:ℝ) else 0) ≤ r)
    (hy : (∑ u, p u * if La u y ≠ Lb u y then (1:ℝ) else 0) ≤ r) :
    |(∑ u, p u * if La u x = La u y then (1:ℝ) else 0)
        - (∑ u, p u * if Lb u x = Lb u y then (1:ℝ) else 0)| ≤ 2 * r := by
  classical
  have hsub : (∑ u, p u * if La u x = La u y then (1:ℝ) else 0)
      - (∑ u, p u * if Lb u x = Lb u y then (1:ℝ) else 0)
      = ∑ u, p u * ((if La u x = La u y then (1:ℝ) else 0)
          - (if Lb u x = Lb u y then (1:ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ u ∈ (Finset.univ : Finset U),
      |p u * ((if La u x = La u y then (1:ℝ) else 0)
        - (if Lb u x = Lb u y then (1:ℝ) else 0))|
      ≤ p u * (if La u x ≠ Lb u x then (1:ℝ) else 0)
        + p u * (if La u y ≠ Lb u y then (1:ℝ) else 0) := by
    intro u _
    rw [abs_mul, abs_of_nonneg (hp u), ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (abs_connection_indicator_change_le (La u) (Lb u) x y) (hp u)
  calc (∑ u, |p u * ((if La u x = La u y then (1:ℝ) else 0)
          - (if Lb u x = Lb u y then (1:ℝ) else 0))|)
      ≤ ∑ u, (p u * (if La u x ≠ Lb u x then (1:ℝ) else 0)
          + p u * (if La u y ≠ Lb u y then (1:ℝ) else 0)) := Finset.sum_le_sum hstep
    _ = (∑ u, p u * if La u x ≠ Lb u x then (1:ℝ) else 0)
          + (∑ u, p u * if La u y ≠ Lb u y then (1:ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ r + r := add_le_add hx hy
    _ = 2 * r := by ring

end Indicators

section ConnectionFunctional

variable {α J U : Type*} [MeasurableSpace α] [Fintype U]

/-- A finite weighted average of the product of two connection coordinates. -/
noncomputable def connectionPairFunctional (q : U → ℝ) (z₁ z₂ : J → α → U → ℝ) (j : J) (a : α) : ℝ :=
  ∑ u, q u * (z₁ j a u * z₂ j a u)

/-- The outer mean of one abstract connection-pair functional. -/
noncomputable def connectionPairMean (κ : Measure α) (q : U → ℝ) (z₁ z₂ : J → α → U → ℝ)
    (j : J) : ℝ :=
  ∫ a, connectionPairFunctional q z₁ z₂ j a ∂κ

/-- The expected squared pointwise maximum of centered connection-pair
functionals.  This has the algebraic shape of the H2.1 quantity, but is not an
exact SBV instantiation until the required conditional laws are constructed. -/
noncomputable def connectionFamilySqMax (κ : Measure α) (q : U → ℝ) (z₁ z₂ : J → α → U → ℝ)
    (Jset : Finset J) (hJ : Jset.Nonempty) : ℝ :=
  ∫ a, (maxAbsCentered Jset hJ (connectionPairFunctional q z₁ z₂) (connectionPairMean κ q z₁ z₂) a) ^ 2 ∂κ

omit [MeasurableSpace α] in
/-- **Oscillation of the abstract connection-pair functional.**

Two `[0,1]`-valued coordinates enter as a product; if each coordinate moves by
at most `2 r`, the product functional moves by at most `4 r`. -/
theorem abs_connectionPairFunctional_change_le
    (q : U → ℝ) (z₁ z₂ : J → α → U → ℝ) (j : J) (r : ℝ)
    (hq : ∀ u, 0 ≤ q u) (hqsum : ∑ u, q u = 1)
    (hz₁ : ∀ a u, z₁ j a u ∈ Set.Icc (0:ℝ) 1)
    (hz₂ : ∀ a u, z₂ j a u ∈ Set.Icc (0:ℝ) 1)
    (hosc₁ : ∀ a b u, |z₁ j a u - z₁ j b u| ≤ 2 * r)
    (hosc₂ : ∀ a b u, |z₂ j a u - z₂ j b u| ≤ 2 * r)
    (a b : α) :
    |connectionPairFunctional q z₁ z₂ j a - connectionPairFunctional q z₁ z₂ j b| ≤ 4 * r := by
  have hmain := abs_weighted_connection_change_le q (z₁ j a) (z₁ j b) (z₂ j a) (z₂ j b)
    hq (fun u => hz₁ a u) (fun u => hz₁ b u) (fun u => hz₂ a u) (fun u => hz₂ b u)
  refine hmain.trans ?_
  calc (∑ u, q u * (|z₁ j a u - z₁ j b u| + |z₂ j a u - z₂ j b u|))
      ≤ ∑ u, q u * (4 * r) := by
        refine Finset.sum_le_sum fun u _ => ?_
        exact mul_le_mul_of_nonneg_left (by linarith [hosc₁ a b u, hosc₂ a b u]) (hq u)
    _ = 4 * r := by rw [← Finset.sum_mul, hqsum, one_mul]

/-- **Finite-family squared-maximum envelope.**

If every pair functional has oscillation at most `4 r`, then

  `E[ max_{i ≠ j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|² ] ≤ 16 r²`.

The maximum stays inside the expectation, and the centering constants are the
true means `ψ_{i,j}`. -/
theorem connectionFamilySqMax_le
    (κ : Measure α) [IsProbabilityMeasure κ]
    (q : U → ℝ) (z₁ z₂ : J → α → U → ℝ)
    (Jset : Finset J) (hJ : Jset.Nonempty) (r : ℝ) (hr : 0 ≤ r)
    (hmeas : ∀ j ∈ Jset, Measurable (connectionPairFunctional q z₁ z₂ j))
    (hint : ∀ j ∈ Jset, Integrable (connectionPairFunctional q z₁ z₂ j) κ)
    (hosc : ∀ j ∈ Jset, ∀ a b,
      |connectionPairFunctional q z₁ z₂ j a - connectionPairFunctional q z₁ z₂ j b| ≤ 4 * r) :
    connectionFamilySqMax κ q z₁ z₂ Jset hJ ≤ 16 * r ^ 2 := by
  have h := integral_maxAbsCentered_sq_le κ Jset hJ (connectionPairFunctional q z₁ z₂)
    (connectionPairMean κ q z₁ z₂) hmeas hint (fun j _ => rfl) hosc (by linarith)
  calc connectionFamilySqMax κ q z₁ z₂ Jset hJ ≤ (4 * r) ^ 2 := h
    _ = 16 * r ^ 2 := by ring

end ConnectionFunctional

#print axioms abs_connection_indicator_change_le
#print axioms abs_connProb_change_le
#print axioms abs_connectionPairFunctional_change_le
#print axioms connectionFamilySqMax_le

end BRTC.CART
