import Mathlib
import BRTC.CART.InSampleConnectionLocality
import BRTC.CART.ConnectionCoupling

/-!
# Sequential pair replacement `Y → Y^(i) → Y^(i,j)`: exact constants

The SBV conditional object `ψ_{i,j}(Y_i,Y_j)` compares two labelled
configurations that differ in the **two** conditioned response coordinates.  The
replacement is performed sequentially,

  `Y → Y^{(i)} → Y^{(i,j)}`,

with leaf maps `L` (original), `M` (intermediate) and `N` (final).  Each step is
governed by its own cutoff cell, `C₁` for the first and `C₂` for the second.

## Constant bookkeeping (Task 2)

| stage | quantity | bound |
| --- | --- | --- |
| one step, one tree, pointwise | `|conn_L − conn_M|` | `1{X ∈ C₁}` |
| two steps, one tree, pointwise | `|conn_L − conn_N|` | `1{X ∈ C₁} + 1{X ∈ C₂}` |
| two steps, one tree, integrated | `E_X|conn_L − conn_N|` | `μ_X(C₁) + μ_X(C₂)` |
| with randomization | same | `P(F₁) + P(F₂) + E μ_X(C₁) + E μ_X(C₂)` |
| two tree coordinates `Z_i Z'_j` | `|ψ(Y) − ψ(Y^{(i,j)})|` | `2 ρ`, `ρ` = the above |

* **How many cutoff cells appear:** exactly two, one per replaced response
  coordinate.
* **Are their masses summed?** Yes — `masses_must_be_summed` shows that the
  single-cell bound is false as soon as the two cells are disjoint, so the two
  masses cannot be replaced by either of them, nor by their maximum.
* **Constant for one tree:** `1` per cutoff cell (`ρ = μ_X(C₁)+μ_X(C₂)` plus
  trunk terms), *not* `2`: only the independent query moves, while the in-sample
  endpoint is handled by subtree separation rather than by leaf stability.
* **After multiplying the two SBV tree coordinates:** the constant is `2`, i.e.
  the oscillation of `ψ_{i,j}` is at most `2ρ` (`abs_psi_osc_le_two_rho`).
  Consequently the squared-maximum envelope constant is `4`, not `16`
  (see `BRTC/CART/ConditionalExactSBVH2Assembly.lean`).
-/

namespace BRTC.CART

open Finset
open scoped Classical

section Pointwise

variable {X node : Type*}

/-- **Two sequential replacements, pointwise.**  Each replacement contributes
its own cutoff cell; the indicators are summed. -/
theorem abs_connection_change_le_two_steps (L M N : X → node) (C₁ C₂ : X → Prop)
    (hout₁ : ∀ x, ¬ C₁ x → L x = M x) (hout₂ : ∀ x, ¬ C₂ x → M x = N x)
    (hsepL : LeafSubset L C₁) (hsepM₁ : LeafSubset M C₁)
    (hsepM₂ : LeafSubset M C₂) (hsepN : LeafSubset N C₂)
    (xi x : X) :
    |(if L x = L xi then (1:ℝ) else 0) - (if N x = N xi then (1:ℝ) else 0)|
      ≤ (if C₁ x then (1:ℝ) else 0) + (if C₂ x then (1:ℝ) else 0) := by
  have h1 := abs_connection_change_le_cutoff_any_endpoint L M C₁ hout₁ hsepL hsepM₁ xi x
  have h2 := abs_connection_change_le_cutoff_any_endpoint M N C₂ hout₂ hsepM₂ hsepN xi x
  calc |(if L x = L xi then (1:ℝ) else 0) - (if N x = N xi then (1:ℝ) else 0)|
      ≤ |(if L x = L xi then (1:ℝ) else 0) - (if M x = M xi then (1:ℝ) else 0)|
        + |(if M x = M xi then (1:ℝ) else 0) - (if N x = N xi then (1:ℝ) else 0)| := by
        exact abs_sub_le _ _ _
    _ ≤ (if C₁ x then (1:ℝ) else 0) + (if C₂ x then (1:ℝ) else 0) := add_le_add h1 h2

end Pointwise

section Integrated

variable {X node : Type*} [Fintype X]

/-- **Two sequential replacements, integrated over the independent query.**
The two cutoff-cell masses are summed. -/
theorem expected_pair_replacement_le_sum_masses (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (L M N : X → node) (C₁ C₂ : X → Prop)
    (hout₁ : ∀ x, ¬ C₁ x → L x = M x) (hout₂ : ∀ x, ¬ C₂ x → M x = N x)
    (hsepL : LeafSubset L C₁) (hsepM₁ : LeafSubset M C₁)
    (hsepM₂ : LeafSubset M C₂) (hsepN : LeafSubset N C₂)
    (xi : X) :
    ∑ x, muX x * |connInd L x xi - connInd N x xi|
      ≤ cellMass muX C₁ + cellMass muX C₂ := by
  have hstep : ∀ x ∈ (univ : Finset X), muX x * |connInd L x xi - connInd N x xi|
      ≤ muX x * (if C₁ x then (1:ℝ) else 0) + muX x * (if C₂ x then (1:ℝ) else 0) := by
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (abs_connection_change_le_two_steps L M N C₁ C₂ hout₁ hout₂ hsepL hsepM₁ hsepM₂
        hsepN xi x) (hmu x)
  calc ∑ x, muX x * |connInd L x xi - connInd N x xi|
      ≤ ∑ x, (muX x * (if C₁ x then (1:ℝ) else 0)
          + muX x * (if C₂ x then (1:ℝ) else 0)) := Finset.sum_le_sum hstep
    _ = cellMass muX C₁ + cellMass muX C₂ := Finset.sum_add_distrib

end Integrated

section TwoTreeCoordinates

variable {U : Type*} [Fintype U]

/-- **Multiplying the two SBV tree coordinates.**

`ψ_{i,j}` averages the *product* `Z_i Z'_j` of the connection indicators of two
independently randomized trees.  If each coordinate's averaged change under the
pair replacement is at most `ρ`, the product changes by at most `2 ρ`.  This is
where the factor `2` — and only a factor `2` — enters. -/
theorem abs_psi_osc_le_two_rho (q : U → ℝ) (hq : ∀ u, 0 ≤ q u)
    (z₁ z₁' z₂ z₂' : U → ℝ)
    (hz₁ : ∀ u, z₁ u ∈ Set.Icc (0:ℝ) 1) (hz₁' : ∀ u, z₁' u ∈ Set.Icc (0:ℝ) 1)
    (hz₂ : ∀ u, z₂ u ∈ Set.Icc (0:ℝ) 1) (hz₂' : ∀ u, z₂' u ∈ Set.Icc (0:ℝ) 1)
    (rho : ℝ)
    (h₁ : ∑ u, q u * |z₁ u - z₁' u| ≤ rho)
    (h₂ : ∑ u, q u * |z₂ u - z₂' u| ≤ rho) :
    |(∑ u, q u * (z₁ u * z₂ u)) - ∑ u, q u * (z₁' u * z₂' u)| ≤ 2 * rho := by
  have hmain := abs_weighted_connection_change_le q z₁ z₁' z₂ z₂' hq hz₁ hz₁' hz₂ hz₂'
  have hsplit : (∑ u, q u * (|z₁ u - z₁' u| + |z₂ u - z₂' u|))
      = (∑ u, q u * |z₁ u - z₁' u|) + ∑ u, q u * |z₂ u - z₂' u| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsplit] at hmain
  linarith

end TwoTreeCoordinates

section Falsification

/-- **Disjoint cutoff cells: the masses must be summed.**

Two sequential replacements with *disjoint* cutoff cells `C₁ = {0}` and
`C₂ = {1}`.  The first replacement changes nothing, the second changes the
connection status of the query `x = 1`, so the bound "expected change
`≤ μ_X(C₁)`" is false: the mass of the second cell is genuinely needed.  (The
correct bound `μ_X(C₁) + μ_X(C₂)` is `expected_pair_replacement_le_sum_masses`.)

Here `xi = 2` is the in-sample endpoint, `μ_X = (1/6, 1/2, 1/3)`, and the second
replacement merges the leaf of `1` with the leaf of `xi`. -/
theorem masses_must_be_summed :
    ∃ (muX : Fin 3 → ℝ) (L M N : Fin 3 → Fin 3) (C₁ C₂ : Fin 3 → Prop) (xi : Fin 3),
      (∀ x, 0 ≤ muX x) ∧ (∑ x, muX x = 1) ∧
      (∀ x, ¬ C₁ x → L x = M x) ∧ (∀ x, ¬ C₂ x → M x = N x) ∧
      (∀ x, ¬ (C₁ x ∧ C₂ x)) ∧
      cellMass muX C₁ < ∑ x, muX x * |connInd L x xi - connInd N x xi| ∧
      ∑ x, muX x * |connInd L x xi - connInd N x xi|
        ≤ cellMass muX C₁ + cellMass muX C₂ := by
  refine ⟨![1/6, 1/2, 1/3], fun z => z, fun z => z, fun z => if z = 1 then 2 else z,
    fun z => z = 0, fun z => z = 1, 2, ?_, by
      norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons], ?_, ?_,
      by decide, ?_, ?_⟩
  · intro x
    fin_cases x <;> norm_num
  · intro x _; rfl
  · intro x hx; simp [hx]
  · rw [cellMass]
    simp only [connInd]
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      show ¬((0:Fin 3) = 2) by decide, show ¬((1:Fin 3) = 2) by decide]
  · rw [cellMass, cellMass]
    simp only [connInd]
    norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      show ¬((0:Fin 3) = 2) by decide, show ¬((1:Fin 3) = 2) by decide]

end Falsification

#print axioms abs_connection_change_le_two_steps
#print axioms expected_pair_replacement_le_sum_masses
#print axioms abs_psi_osc_le_two_rho
#print axioms masses_must_be_summed

end BRTC.CART
