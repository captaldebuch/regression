import Mathlib
import BRTC.CART.SubtreeSeparation

/-!
# Integrating the in-sample connection change over the independent query

`BRTC/CART/SubtreeSeparation.lean` gives the pointwise bound

  `|1{L(X)=L(X_i)} − 1{L'(X)=L'(X_i)}| ≤ 1{X ∈ C}`

for an independent query `X` and an **in-sample** endpoint `X_i` lying in the
affected cutoff cell `C`, with no stability assumption on `L(X_i)`.  Here that
bound is integrated over the law of the independent query and over the tree
randomization.

The three theorems are, in increasing generality:

* `expected_connection_change_le_cellMass` — one tree, one cutoff cell: the
  expected connection change is at most the **population mass** `μ_X(C)` of the
  affected cutoff cell.  The mass is never replaced by `1`, and no depth or
  balance quantity appears.
* `expected_connection_change_le_two_cellMass` — two different cutoff cells:
  the masses are **summed**.
* `randomized_connection_change_le_trunk_add_mass` — averaging over the tree
  randomization, with a trunk-failure event `F` on which nothing is assumed:

    `E_Θ E_X |conn_Y(X,X_i) − conn_{Y'}(X,X_i)| ≤ P(F) + E_Θ[ μ_X(C_Θ) ]`.

  This is the "sum of population masses of affected cutoff cells + trunk-failure
  terms" bound, and it remains valid although `X_i` is an in-sample point:
  the in-sample endpoint enters only through the hypothesis `X_i ∈ C_Θ`, never
  through a stability requirement.
-/

namespace BRTC.CART

open Finset
open scoped Classical

section QueryIntegration

variable {X node : Type*} [Fintype X]

/-- The realized connection indicator `1{L(x) = L(xi)}`. -/
noncomputable def connInd (L : X → node) (x xi : X) : ℝ := if L x = L xi then 1 else 0

/-- The population mass `μ_X(C)` of a cell. -/
noncomputable def cellMass (muX : X → ℝ) (C : X → Prop) : ℝ :=
  ∑ x, muX x * (if C x then (1:ℝ) else 0)

lemma cellMass_nonneg (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x) (C : X → Prop) :
    0 ≤ cellMass muX C := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg (hmu x) ?_
  split <;> norm_num

/-- **Task 3, one cutoff cell.**  The expected change of the in-sample
connection indicator is at most the population mass of the affected cutoff
cell. -/
theorem expected_connection_change_le_cellMass (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (L L' : X → node) (C : X → Prop)
    (hout : ∀ x, ¬ C x → L x = L' x)
    (hsep : LeafSubset L C) (hsep' : LeafSubset L' C)
    (xi : X) (hxi : C xi) :
    ∑ x, muX x * |connInd L x xi - connInd L' x xi| ≤ cellMass muX C := by
  refine Finset.sum_le_sum fun x _ => ?_
  exact mul_le_mul_of_nonneg_left
    (abs_connection_change_le_cutoff L L' C hout hsep hsep' xi hxi x) (hmu x)

/-- **Task 3, two cutoff cells.**  With different cutoff cells in the two trees
the masses are summed. -/
theorem expected_connection_change_le_two_cellMass (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (L L' : X → node) (C C' : X → Prop)
    (hout : ∀ x, ¬ C x → ¬ C' x → L x = L' x)
    (hsep : LeafSubset L C) (hsep' : LeafSubset L' C')
    (xi : X) (hxi : C xi) (hxi' : C' xi) :
    ∑ x, muX x * |connInd L x xi - connInd L' x xi|
      ≤ cellMass muX C + cellMass muX C' := by
  have hstep : ∀ x ∈ (univ : Finset X), muX x * |connInd L x xi - connInd L' x xi|
      ≤ muX x * (if C x then (1:ℝ) else 0) + muX x * (if C' x then (1:ℝ) else 0) := by
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (abs_connection_change_le_union L L' C C' hout hsep hsep' xi hxi hxi' x) (hmu x)
  calc ∑ x, muX x * |connInd L x xi - connInd L' x xi|
      ≤ ∑ x, (muX x * (if C x then (1:ℝ) else 0)
          + muX x * (if C' x then (1:ℝ) else 0)) := Finset.sum_le_sum hstep
    _ = cellMass muX C + cellMass muX C' := Finset.sum_add_distrib

end QueryIntegration

section Randomized

variable {X node U : Type*} [Fintype X] [Fintype U]

/-- **Task 3, full form.**

Averaging over the tree randomization `u` with weights `p`, and over the
independent query with law `muX`:

  `E_Θ E_X |conn_Y(X,X_i) − conn_{Y'}(X,X_i)| ≤ P(trunk failure)
      + E_Θ[ μ_X(C_Θ) ]`.

On the trunk-failure event `F` nothing at all is assumed about the two trees;
off it, the geometry of `BRTC/CART/SubtreeSeparation.lean` is assumed, with the
in-sample endpoint `xi` in the affected cutoff cell.  No stability of the
terminal leaf of `xi` is required. -/
theorem randomized_connection_change_le_trunk_add_mass
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u)
    (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x) (hmusum : ∑ x, muX x = 1)
    (L L' : U → X → node) (C : U → X → Prop) (F : U → Prop) (xi : X)
    (hgood : ∀ u, ¬ F u →
      (∀ x, ¬ C u x → L u x = L' u x) ∧ LeafSubset (L u) (C u) ∧ LeafSubset (L' u) (C u))
    (hxi : ∀ u, ¬ F u → C u xi) :
    ∑ u, p u * (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
      ≤ (∑ u, p u * (if F u then (1:ℝ) else 0)) + ∑ u, p u * cellMass muX (C u) := by
  have hstep : ∀ u ∈ (univ : Finset U),
      p u * (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
        ≤ p u * (if F u then (1:ℝ) else 0) + p u * cellMass muX (C u) := by
    intro u _
    by_cases hF : F u
    · have hbound : (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|) ≤ 1 := by
        calc (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
            ≤ ∑ x, muX x * 1 := by
              refine Finset.sum_le_sum fun x _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hmu x)
              rw [connInd, connInd, abs_le]
              constructor <;> (split <;> split <;> norm_num)
          _ = 1 := by rw [Finset.sum_congr rfl (fun x _ => mul_one (muX x)), hmusum]
      have h1 : p u * (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
          ≤ p u * 1 := mul_le_mul_of_nonneg_left hbound (hp u)
      have h2 : 0 ≤ p u * cellMass muX (C u) :=
        mul_nonneg (hp u) (cellMass_nonneg muX hmu (C u))
      rw [if_pos hF]
      linarith
    · obtain ⟨hout, hsep, hsep'⟩ := hgood u hF
      have h1 : (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
          ≤ cellMass muX (C u) :=
        expected_connection_change_le_cellMass muX hmu (L u) (L' u) (C u) hout hsep hsep'
          xi (hxi u hF)
      have h2 : p u * (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
          ≤ p u * cellMass muX (C u) := mul_le_mul_of_nonneg_left h1 (hp u)
      rw [if_neg hF]
      linarith
  calc ∑ u, p u * (∑ x, muX x * |connInd (L u) x xi - connInd (L' u) x xi|)
      ≤ ∑ u, (p u * (if F u then (1:ℝ) else 0) + p u * cellMass muX (C u)) :=
        Finset.sum_le_sum hstep
    _ = (∑ u, p u * (if F u then (1:ℝ) else 0)) + ∑ u, p u * cellMass muX (C u) :=
        Finset.sum_add_distrib

end Randomized

#print axioms expected_connection_change_le_cellMass
#print axioms expected_connection_change_le_two_cellMass
#print axioms randomized_connection_change_le_trunk_add_mass

end BRTC.CART
