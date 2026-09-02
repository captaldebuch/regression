import Mathlib
import BRTC.CART.InSampleConnectionLocality
import BRTC.CART.ArgmaxStability
import BRTC.CART.BoundedScoreWobble

/-!
# The critical-subtree invariant `B_{j,n}` (Part I)

For a response replacement at index `j`, let `Anc` be the ancestor chain of the
training point `X_j` in the original CART tree, let `N v` be the empirical
occupancy of the ancestor node `v`, `mass v = P_X(A_v | D_n)` the population
mass of its cell, `M v` the empirical top-two CART score margin at `v`, `k_n` a
deterministic cutoff and `B_n` the response truncation level.  Define

  `B_{j,n} = Σ_{v ∈ Anc, N_v > k_n} mass v · 1{M_v ≤ 24 B_n²/N_v}
              + P_X(C_{j,k_n})`.

Where the constant `24` comes from (`LEAN_PROVED`):

* one response replacement moves every candidate CART score by at most
  `η_v = 12 B_n²/N_v` (`BRTC.CART.cartGain_left_wobble_le` /
  `cartGain_right_wobble_le`);
* the argmax at `v` is therefore unchanged as soon as the top-two margin
  exceeds `2 η_v = 24 B_n²/N_v`
  (`BRTC.CART.maximizer_eq_of_stable_strict_winner`), which is exactly
  `chosen_split_stable_of_margin_gt_threshold` below.

So the indicator `1{M_v ≤ 24 B_n²/N_v}` is precisely the complement of the
event on which the split at `v` provably does not move, and `B_{j,n}` is a
*mass-weighted* budget: the depth of the tree never enters, and the masses are
retained.

## Main results

* `chosen_split_stable_of_margin_gt_threshold` (LEAN_PROVED) — the `24 B²/N`
  threshold, derived from the score-wobble bound and argmax stability.
* `cellMass_le_criticalSubtreeBudget` (LEAN_PROVED) — a mass-union bound: if the
  affected region is contained in the union of the margin-failing ancestor
  cells above the cutoff and the cutoff cell, its mass is at most `B_{j,n}`.
* `insample_connection_change_le_criticalSubtreeBudget` (LEAN_PROVED) — the
  Part I conclusion: the expected change of the **in-sample** connection
  indicator caused by the replacement at `j` is at most `B_{j,n}`, with the
  training endpoint handled by subtree separation and **not** by any stability
  of its terminal leaf.
-/

namespace BRTC.CART

open Finset
open scoped Classical

section Threshold

/-- **The `24 B²/N` threshold.**  If every candidate score moves by at most
`12 B²/N` (the single-response wobble bound) and the empirical top-two margin at
the node exceeds `24 B²/N`, the selected split does not change. -/
theorem chosen_split_stable_of_margin_gt_threshold {split : Type*} [DecidableEq split]
    (score score' : split → ℝ) (best chosen : split) (Bn : ℝ) (Nv : ℝ) (hNv : 0 < Nv)
    (hwobble : ∀ s, |score' s - score s| ≤ 12 * Bn ^ 2 / Nv)
    (hmargin : ∀ s, s ≠ best → score s + 24 * Bn ^ 2 / Nv < score best)
    (hchosen : ∀ s, score' s ≤ score' chosen) :
    chosen = best := by
  refine maximizer_eq_of_stable_strict_winner score score' best chosen (12 * Bn ^ 2 / Nv)
    (by positivity) hwobble ?_ hchosen
  intro s hs
  have h := hmargin s hs
  have : 2 * (12 * Bn ^ 2 / Nv) = 24 * Bn ^ 2 / Nv := by ring
  rw [this]
  exact h

end Threshold

section Budget

variable {X node : Type*} [Fintype X] [DecidableEq node]

/-- The margin part of the critical-subtree invariant: a mass-weighted sum over
the ancestors of `X_j` whose occupancy is above the cutoff. -/
noncomputable def criticalMarginBudget (mass : node → ℝ) (N : node → ℝ) (M : node → ℝ)
    (kn : ℝ) (Bn : ℝ) (Anc : Finset node) : ℝ :=
  ∑ v ∈ Anc.filter (fun v => kn < N v),
    mass v * (if M v ≤ 24 * Bn ^ 2 / N v then (1:ℝ) else 0)

/-- The critical-subtree invariant `B_{j,n}`. -/
noncomputable def criticalSubtreeBudget (mass : node → ℝ) (N : node → ℝ) (M : node → ℝ)
    (kn : ℝ) (Bn : ℝ) (Anc : Finset node) (cutoffMass : ℝ) : ℝ :=
  criticalMarginBudget mass N M kn Bn Anc + cutoffMass

lemma criticalMarginBudget_nonneg {mass : node → ℝ} (hmass : ∀ v, 0 ≤ mass v)
    (N M : node → ℝ) (kn Bn : ℝ) (Anc : Finset node) :
    0 ≤ criticalMarginBudget mass N M kn Bn Anc := by
  refine Finset.sum_nonneg fun v _ => mul_nonneg (hmass v) ?_
  split <;> norm_num

/-- The set of ancestors that are above the cutoff **and** margin-failing. -/
noncomputable def criticalNodes (N M : node → ℝ) (kn Bn : ℝ) (Anc : Finset node) :
    Finset node :=
  Anc.filter (fun v => kn < N v ∧ M v ≤ 24 * Bn ^ 2 / N v)

/-- The margin budget is exactly the mass of the critical ancestors. -/
lemma sum_criticalNodes_eq_criticalMarginBudget (mass : node → ℝ)
    (N M : node → ℝ) (kn Bn : ℝ) (Anc : Finset node) :
    ∑ v ∈ criticalNodes N M kn Bn Anc, mass v = criticalMarginBudget mass N M kn Bn Anc := by
  rw [criticalMarginBudget]
  have hterm : ∀ v : node, mass v * (if M v ≤ 24 * Bn ^ 2 / N v then (1:ℝ) else 0)
      = if M v ≤ 24 * Bn ^ 2 / N v then mass v else 0 := by
    intro v; split <;> simp
  rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_filter, criticalNodes,
    Finset.filter_filter]

/-- **Mass-union bound.**  If the affected region `S` is contained in the union
of the cells of the critical ancestors and of the cutoff cell, then its
population mass is at most the critical-subtree budget. -/
theorem cellMass_le_criticalSubtreeBudget (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (S : X → Prop) (cell : node → X → Prop) (C : X → Prop)
    (mass : node → ℝ) (N M : node → ℝ) (kn Bn : ℝ) (Anc : Finset node)
    (hmass : ∀ v, cellMass muX (cell v) ≤ mass v)
    (hcover : ∀ x, S x → (∃ v ∈ criticalNodes N M kn Bn Anc, cell v x) ∨ C x) :
    cellMass muX S
      ≤ criticalSubtreeBudget mass N M kn Bn Anc (cellMass muX C) := by
  have hpt : ∀ x ∈ (univ : Finset X), muX x * (if S x then (1:ℝ) else 0)
      ≤ (∑ v ∈ criticalNodes N M kn Bn Anc, muX x * (if cell v x then (1:ℝ) else 0))
        + muX x * (if C x then (1:ℝ) else 0) := by
    intro x _
    have hnn1 : 0 ≤ ∑ v ∈ criticalNodes N M kn Bn Anc,
        muX x * (if cell v x then (1:ℝ) else 0) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (hmu x) (by split <;> norm_num)
    have hnn2 : 0 ≤ muX x * (if C x then (1:ℝ) else 0) :=
      mul_nonneg (hmu x) (by split <;> norm_num)
    by_cases hS : S x
    · rw [if_pos hS, mul_one]
      rcases hcover x hS with ⟨v, hv, hcell⟩ | hC
      · have hterm : muX x ≤ ∑ v ∈ criticalNodes N M kn Bn Anc,
            muX x * (if cell v x then (1:ℝ) else 0) := by
          have hsingle := Finset.single_le_sum
            (f := fun v => muX x * (if cell v x then (1:ℝ) else 0))
            (fun v _ => mul_nonneg (hmu x) (by split <;> norm_num)) hv
          simp only [if_pos hcell, mul_one] at hsingle
          exact hsingle
        linarith
      · rw [if_pos hC, mul_one] at hnn2 ⊢
        linarith
    · rw [if_neg hS, mul_zero]
      linarith
  have hsum : cellMass muX S
      ≤ (∑ x, ∑ v ∈ criticalNodes N M kn Bn Anc, muX x * (if cell v x then (1:ℝ) else 0))
        + cellMass muX C := by
    calc cellMass muX S
        ≤ ∑ x, ((∑ v ∈ criticalNodes N M kn Bn Anc,
              muX x * (if cell v x then (1:ℝ) else 0))
            + muX x * (if C x then (1:ℝ) else 0)) := Finset.sum_le_sum hpt
      _ = _ := Finset.sum_add_distrib
  refine hsum.trans ?_
  rw [criticalSubtreeBudget]
  have hswap : (∑ x, ∑ v ∈ criticalNodes N M kn Bn Anc,
        muX x * (if cell v x then (1:ℝ) else 0))
      = ∑ v ∈ criticalNodes N M kn Bn Anc, cellMass muX (cell v) := by
    simp only [cellMass]
    rw [Finset.sum_comm]
  rw [hswap]
  have h1 : ∑ v ∈ criticalNodes N M kn Bn Anc, cellMass muX (cell v)
      ≤ ∑ v ∈ criticalNodes N M kn Bn Anc, mass v :=
    Finset.sum_le_sum fun v _ => hmass v
  have h2 : ∑ v ∈ criticalNodes N M kn Bn Anc, mass v
      = criticalMarginBudget mass N M kn Bn Anc :=
    sum_criticalNodes_eq_criticalMarginBudget mass N M kn Bn Anc
  linarith

/-- **Part I conclusion.**  The expected change of the in-sample connection
indicator under a response replacement at index `j` is at most the
critical-subtree budget `B_{j,n}`.

The independent query is integrated against `muX`; the training endpoint `xi`
is *not* treated as an independent query — it enters only through `S xi` (it
lies in the affected region) and through the subtree-separation hypotheses.  No
stability of the terminal leaf of `xi` is assumed. -/
theorem insample_connection_change_le_criticalSubtreeBudget
    {leafnode : Type*} (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (L L' : X → leafnode) (S : X → Prop)
    (hout : ∀ x, ¬ S x → L x = L' x)
    (hsep : LeafSubset L S) (hsep' : LeafSubset L' S)
    (xi : X) (hxi : S xi)
    (cell : node → X → Prop) (C : X → Prop)
    (mass : node → ℝ) (N M : node → ℝ) (kn Bn : ℝ) (Anc : Finset node)
    (hmass : ∀ v, cellMass muX (cell v) ≤ mass v)
    (hcover : ∀ x, S x → (∃ v ∈ criticalNodes N M kn Bn Anc, cell v x) ∨ C x) :
    ∑ x, muX x * |connInd L x xi - connInd L' x xi|
      ≤ criticalSubtreeBudget mass N M kn Bn Anc (cellMass muX C) := by
  refine le_trans
    (expected_connection_change_le_cellMass muX hmu L L' S hout hsep hsep' xi hxi) ?_
  exact cellMass_le_criticalSubtreeBudget muX hmu S cell C mass N M kn Bn Anc
    hmass hcover

end Budget

#print axioms chosen_split_stable_of_margin_gt_threshold
#print axioms cellMass_le_criticalSubtreeBudget
#print axioms insample_connection_change_le_criticalSubtreeBudget

end BRTC.CART
