import Mathlib
import BRTC.CART.PathRecursion
import BRTC.CART.ArgmaxStability

/-!
# Query paths, query cells and the first-divergence principle

This module introduces the *query-side* geometry that is missing from the
earlier path modules: a query point `x` follows its own path down the tree, and
the node cells `A_v` are the sets of query points that actually reach `v`.

* `queryPath descend chosen root x t` is the node occupied at depth `t` by the
  query `x` in the tree whose split at node `v` and depth `t` is `chosen t v`;
  the child is selected by `descend v i x` (this is where the query enters).
* `queryCell descend chosen root depth v = A_v` is the set of queries reaching
  the node `v` at some depth `≤ depth`.  Including the terminal horizon is
  essential when a stable-trunk cutoff is attained exactly at `depth`.
* `marginFailNode score chosen η depth v` is the event `bad_v`:
  at some depth `t < depth` the CART margin at `v` between the selected split
  and some competitor is **at most** `2 * η t`.

The main results are deterministic:

* `exists_first_divergence_node`: if the two query paths end in different
  terminal leaves, there is a *first divergent node* `v`, i.e. a depth `t` at
  which both paths sit at the same node `v` (so `x ∈ A_v`) while the two trees
  select different splits at `v`;
* `divergence_tail_or_marginFail`: at such a node, either the response-tail
  event holds, or the margin at `v` is at most twice the certified perturbation;
* `changed_subset_tail_union_cell_inter_bad`: the event inclusion

    `{x | leaf_Y x ≠ leaf_Y' x} ⊆ {x | tail} ∪ ⋃ v, ({x | bad v} ∩ A_v)`.

Nothing here is assumed: the inclusion is derived from `PathRecursion` and
`ArgmaxStability`.
-/

namespace BRTC.CART

section Deterministic

variable {X node split : Type*}

/-- The path of the query point `x`: `queryPath descend chosen root x t` is the
node occupied at depth `t`. -/
def queryPath (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (x : X) : ℕ → node
  | 0 => root
  | (t + 1) =>
      descend (queryPath descend chosen root x t)
        (chosen t (queryPath descend chosen root x t)) x

@[simp] theorem queryPath_zero (descend : node → split → X → node)
    (chosen : ℕ → node → split) (root : node) (x : X) :
    queryPath descend chosen root x 0 = root := rfl

@[simp] theorem queryPath_succ (descend : node → split → X → node)
    (chosen : ℕ → node → split) (root : node) (x : X) (t : ℕ) :
    queryPath descend chosen root x (t + 1)
      = descend (queryPath descend chosen root x t)
          (chosen t (queryPath descend chosen root x t)) x := rfl

/-- The query cell `A_v`: the set of query points that reach `v` at some depth
up to and including `depth`.  First-divergence arguments still use internal
nodes at times `t < depth`; the weak inequality ensures that a cutoff cell at
the terminal horizon is not empty by definition. -/
def queryCell (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (depth : ℕ) (v : node) : Set X :=
  {x | ∃ t, t ≤ depth ∧ queryPath descend chosen root x t = v}

/-- `bad_v`: at some depth `t < depth` the margin at node `v` between the
selected split and some competitor is at most `2 * η t`. -/
def marginFailNode (score : ℕ → node → split → ℝ) (chosen : ℕ → node → split)
    (η : ℕ → ℝ) (depth : ℕ) (v : node) : Prop :=
  ∃ t, t < depth ∧ ∃ i, i ≠ chosen t v ∧
    score t v (chosen t v) ≤ score t v i + 2 * η t

/-- **First divergence.**  If the original and the perturbed query paths end in
different terminal leaves, there is a depth `t < depth` at which

* both paths occupy the *same* node `v` (equality of node and query cell
  immediately before divergence),
* the query belongs to the original cell `A_v`,
* the two trees select *different* splits at `v`. -/
theorem exists_first_divergence_node
    (descend : node → split → X → node) (chosen chosen' : ℕ → node → split)
    (root : node) (depth : ℕ) (x : X)
    (hne : queryPath descend chosen root x depth
      ≠ queryPath descend chosen' root x depth) :
    ∃ t v, t < depth ∧
      queryPath descend chosen root x t = v ∧
      queryPath descend chosen' root x t = v ∧
      x ∈ queryCell descend chosen root depth v ∧
      chosen t v ≠ chosen' t v := by
  obtain ⟨t, ht, hst, hact⟩ :=
    terminal_path_change_has_action_change (state := node) (action := split)
      depth (fun v i => descend v i x)
      (queryPath descend chosen root x) (queryPath descend chosen' root x)
      (fun t => chosen t (queryPath descend chosen root x t))
      (fun t => chosen' t (queryPath descend chosen' root x t))
      rfl (fun t _ => rfl) (fun t _ => rfl) hne
  refine ⟨t, queryPath descend chosen root x t, ht, rfl, hst.symm,
    ⟨t, Nat.le_of_lt ht, rfl⟩, ?_⟩
  intro hcon
  exact hact (by rw [hcon, hst])

/-- **Divergence forces a tail failure or a small margin.**

If, off the tail event, every candidate score moves by at most `η t`, and if the
perturbed tree selects a maximizer of the perturbed scores, then two different
selections at a common node `v` force the tail event or a margin failure at
`v`. -/
theorem divergence_tail_or_marginFail
    [DecidableEq split]
    (score score' : ℕ → node → split → ℝ) (chosen chosen' : ℕ → node → split)
    (η : ℕ → ℝ) (depth : ℕ) (tail : Prop) (t : ℕ) (v : node)
    (ht : t < depth)
    (hη : ∀ t, 0 ≤ η t)
    (hwobble : ¬ tail → ∀ t v i, |score' t v i - score t v i| ≤ η t)
    (hmax' : ∀ t v i, score' t v i ≤ score' t v (chosen' t v))
    (hdiff : chosen t v ≠ chosen' t v) :
    tail ∨ marginFailNode score chosen η depth v := by
  by_cases htail : tail
  · exact Or.inl htail
  · refine Or.inr ?_
    by_contra hbad
    -- no margin failure at `v` means a strict `2η`-margin for the selected split
    have hmargin : ∀ i, i ≠ chosen t v →
        score t v i + 2 * η t < score t v (chosen t v) := by
      intro i hi
      by_contra hcon
      exact hbad ⟨t, ht, i, hi, by linarith [not_lt.mp hcon]⟩
    have := maximizer_eq_of_stable_strict_winner (score t v) (score' t v)
      (chosen t v) (chosen' t v) (η t) (hη t)
      (fun i => hwobble htail t v i) hmargin (fun i => hmax' t v i)
    exact hdiff this.symm

/-- **Event inclusion (Task 2).**

The set of queries whose terminal leaf changes is contained in the tail event
together with the union, over internal nodes, of the *intersection* of the
margin-failure event at that node with the node's query cell `A_v`.

The cells are genuinely present: no query cell is replaced by the whole space. -/
theorem changed_subset_tail_union_cell_inter_bad
    [DecidableEq split]
    (score score' : ℕ → node → split → ℝ) (chosen chosen' : ℕ → node → split)
    (descend : node → split → X → node) (root : node)
    (η : ℕ → ℝ) (depth : ℕ) (tail : Prop)
    (hη : ∀ t, 0 ≤ η t)
    (hwobble : ¬ tail → ∀ t v i, |score' t v i - score t v i| ≤ η t)
    (hmax' : ∀ t v i, score' t v i ≤ score' t v (chosen' t v)) :
    {x : X | queryPath descend chosen root x depth
        ≠ queryPath descend chosen' root x depth}
      ⊆ {_x : X | tail} ∪
        ⋃ v, ({_x : X | marginFailNode score chosen η depth v} ∩
          queryCell descend chosen root depth v) := by
  intro x hx
  obtain ⟨t, v, ht, _hpv, _hpv', hcell, hdiff⟩ :=
    exists_first_divergence_node descend chosen chosen' root depth x hx
  rcases divergence_tail_or_marginFail score score' chosen chosen' η depth tail
      t v ht hη hwobble hmax' hdiff with htail | hbad
  · exact Or.inl htail
  · exact Or.inr (Set.mem_iUnion.mpr ⟨v, ⟨hbad, hcell⟩⟩)

end Deterministic

#print axioms exists_first_divergence_node
#print axioms divergence_tail_or_marginFail
#print axioms changed_subset_tail_union_cell_inter_bad

end BRTC.CART
