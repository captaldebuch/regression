import Mathlib
import BRTC.CART.QueryPath

/-!
# Falsification of the naive alternatives (Task 1)

Each tempting shortcut is either refuted by a finite counterexample or shown to
require a hypothesis that is not available.  The claims, in the numbering of
the task:

1. *"a fully grown CART tree has depth `O(log a_n)`"* — **false**;
   see `BRTC.CART.depth_not_logarithmic` in
   `BRTC/CART/TrunkCounterexamples.lean` (no constant `C` satisfies
   `n ≤ C log n`; a comb-shaped fully grown tree has depth of order `a`).
   Consequently no crude union bound over the depth is admissible, which is the
   reason for the mass-weighted budget.
2. *"bounded noise density alone gives `P(M_v ≤ t) ≤ C t`"* — **false**.
   `duplicate_split_forces_marginFail` shows that whenever two candidate splits
   induce the same empirical score (in particular whenever two thresholds
   induce the same partition of the node), the margin is `0` and the
   margin-failure event holds *identically*, whatever the noise density.  Then
   `P(M_v ≤ t) = 1` for all `t ≥ 0`, and
   `degenerate_margin_no_linear_bound` shows this admits no bound `C t`.
3. *"a fixed-query path-change probability is automatically small"* — **false**.
   `path_change_set_is_everything` exhibits a tree and a single response
   replacement for which the query path changes for *every* query point, i.e.
   with probability one.  A leaf-change probability is only small when the
   margin condition at the traversed nodes is available.
4. *"overlap loss is exactly the SBV H2.1 quantity"* — **false**.
   `max_inside_expectation_gt_max_of_expectations` shows that the expectation
   of a pointwise maximum can be strictly larger than the maximum of the
   expectations (`1` versus `1/2`).  An averaged overlap loss is a quantity of
   the second kind, whereas H2.1 has the maximum over index pairs *inside* the
   expectation, all pairs being evaluated at the same labelled configuration.
5. *"a bounded margin density remains uniform over all empirical CART splits"*
   — **false**, and for two independent reasons.  First, duplicate candidate
   partitions create an atom at zero of the margin
   (`duplicate_split_forces_marginFail`), so no density exists for the pair
   difference.  Second, even with a nondegenerate pair difference, a small-ball
   bound must be summed over the candidate pairs, and
   `union_bound_over_splits_needs_a_count` shows the union bound is vacuous
   without controlling the number of pairs.
-/

namespace BRTC.CART

section MarginAtoms

variable {node split : Type*}

/-- **Duplicate candidate splits create an atom of the margin at zero.**

If two distinct candidate splits carry the same CART score at a node — which is
exactly what happens when two thresholds induce the same partition of the node,
and also at any exact tie — then the margin-failure event at that node holds
identically, for every certified perturbation level `η ≥ 0`.  So `P(bad_v) = 1`
and no anti-concentration hypothesis on the response distribution can help. -/
theorem duplicate_split_forces_marginFail
    (score : ℕ → node → split → ℝ) (chosen : ℕ → node → split) (η : ℕ → ℝ)
    (depth t : ℕ) (v : node) (i : split)
    (ht : t < depth) (hi : i ≠ chosen t v) (hη : 0 ≤ η t)
    (hdup : score t v i = score t v (chosen t v)) :
    marginFailNode score chosen η depth v :=
  ⟨t, ht, i, hi, by rw [hdup] at *; linarith⟩

/-- **An atom at zero destroys every linear small-ball bound.**

If the margin distribution function satisfies `P(M ≤ t) = 1` for all `t ≥ 0`
(the situation created by duplicate candidate partitions), then there is no
constant `C` with `P(M ≤ t) ≤ C t` for all `t > 0`. -/
theorem degenerate_margin_no_linear_bound (P : ℝ → ℝ)
    (hP : ∀ t : ℝ, 0 ≤ t → P t = 1) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 < t → P t ≤ C * t := by
  rintro ⟨C, hC⟩
  have hpos : (0:ℝ) < 1 / (|C| + 1) := by positivity
  have h1 : P (1 / (|C| + 1)) = 1 := hP _ (le_of_lt hpos)
  have h2 := hC (1 / (|C| + 1)) hpos
  rw [h1] at h2
  have h3 : C * (1 / (|C| + 1)) ≤ |C| * (1 / (|C| + 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt hpos)
  have h4 : |C| * (1 / (|C| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- **A union bound over candidate splits is vacuous without a count.**

Even a perfect small-ball estimate `C √ε` per pair of candidate splits gives
nothing after a union bound unless the number `m` of pairs is controlled: for
every `C > 0` and every `ε > 0` there is an `m` for which the union bound
exceeds `1`.  This is why a finite threshold grid (or a minimum child size) is
needed in the analytic route of Task 5. -/
theorem union_bound_over_splits_needs_a_count (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ m : ℕ, 1 < (m : ℝ) * (C * Real.sqrt ε) := by
  have hb : 0 < C * Real.sqrt ε := by
    have : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (C * Real.sqrt ε))
  refine ⟨m, ?_⟩
  rw [div_lt_iff₀ hb] at hm
  linarith

end MarginAtoms

section FixedQuery

/-- Descent rule of the counterexample tree: a binary tree on `ℕ`. -/
private def naiveDescend : ℕ → Fin 2 → Unit → ℕ := fun v s _ => 2 * v + (s : ℕ) + 1

/-- The original tree always selects the left split. -/
private def naiveChosen : ℕ → ℕ → Fin 2 := fun _ _ => 0

/-- The perturbed tree selects the right split at the root. -/
private def naiveChosen' : ℕ → ℕ → Fin 2 := fun _ v => if v = 0 then 1 else 0

/-- **A fixed-query path-change probability need not be small.**

For this tree, a single change of the split selected at the root moves *every*
query point to a different node at depth one: the leaf-change set is the whole
query space, so its probability is `1` under any query law.  Hence claim 3 is
false: only the margin condition at the traversed nodes can make the
leaf-change probability small. -/
theorem path_change_set_is_everything :
    {x : Unit | queryPath naiveDescend naiveChosen 0 x 1
      ≠ queryPath naiveDescend naiveChosen' 0 x 1} = Set.univ := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  show naiveDescend 0 (naiveChosen 0 0) x ≠ naiveDescend 0 (naiveChosen' 0 0) x
  norm_num [naiveDescend, naiveChosen, naiveChosen']

end FixedQuery

section MaxInsideExpectation

/-- **The maximum inside the expectation is not the maximum of the
expectations.**

Two functionals on a two-point configuration space, each with mean `1/2`, whose
pointwise maximum has mean `1`.  Any "overlap loss" defined by averaging first
therefore differs from the H2.1 quantity, in which the maximum over index pairs
is taken pointwise in the common labelled configuration. -/
theorem max_inside_expectation_gt_max_of_expectations :
    ∃ f g : Bool → ℝ,
      (f true + f false) / 2 = 1 / 2 ∧
      (g true + g false) / 2 = 1 / 2 ∧
      (max (f true) (g true) + max (f false) (g false)) / 2 = 1 ∧
      (1:ℝ) / 2 < 1 := by
  refine ⟨fun b => if b then 1 else 0, fun b => if b then 0 else 1, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end MaxInsideExpectation

#print axioms duplicate_split_forces_marginFail
#print axioms degenerate_margin_no_linear_bound
#print axioms union_bound_over_splits_needs_a_count
#print axioms path_change_set_is_everything
#print axioms max_inside_expectation_gt_max_of_expectations

end BRTC.CART
