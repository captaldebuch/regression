import Mathlib
import BRTC.CART.QueryPath
import BRTC.CART.ScoreLocality

/-!
# The stable-trunk / arbitrary-fringe theorem

This is the principal new *deterministic* result.  It replaces the unrealistic
"stability down to the leaves" requirement by: **stability of the trunk only**,
with completely arbitrary behaviour below a cutoff.

## Setting

Fix a labelled sample, a query type `X`, the covariate positions `pos : ι → X`
of the observations, a node type `node` carrying observation index sets
`idx : node → Finset ι`, a finite candidate-split type `split`, and the routing
map `descend : node → split → X → node` (a point `x` at node `v` whose split is
`s` moves to `descend v s x`).  Two selection rules are given: `chosen` for the
original responses `Y`, and `chosen'` for the responses `Y⁽ʲ⁾` in which the
single response `Y_j` has been replaced.  All covariates, admissible splits,
subsample and auxiliary randomness are held fixed — this is the coupling (A5);
only the responses move, which is why the two trees share `descend`, `idx`,
`pos` and `root`.

Two purely structural hypotheses about CART geometry are used:

* `hnest`: a child's observation set is contained in its parent's;
* `hroute`: if observation `a` belongs to the child that the query `x` enters,
  then `a` itself enters that child.  (The child of a node is the set of
  observations routed to it; this is exactly what "the same split routes points
  the same way" means.)

Neither is a stability assumption.

## Objects

* `jChain t` — the node occupied at depth `t` by observation `j` itself; any
  query-path node containing `j` must coincide with this chain at that depth.
* `cutoffDepth` — the first depth at which the `j`-chain node has at most `k`
  observations (capped at `depth`).
* `cutoffCell` — the query cell `C_{j,k}` of that node.
* `trunkMarginFailure` — some `j`-chain node **above** the cutoff (i.e. with
  more than `k` observations) has empirical margin at most twice the certified
  score wobble.
* `trunkFailure = tail ∨ trunkMarginFailure` where `tail` is the event on which
  the bounded-response wobble certificate itself fails.

## Results

* `queryPath_eq_jChain_of_mem_idx`: a query that reaches a node containing `j`
  has followed `j`'s own path so far (locality of the `j`-chain).
* `trunk_paths_agree`: on `¬ trunkFailure` the two trees make **identical**
  decisions at every depth up to the cutoff — for every query.
* `leafChange_subset_trunkFailure_union_cutoffCell`: the principal theorem,

    `{x | leaf_Y(x) ≠ leaf_{Y⁽ʲ⁾}(x)} ⊆ {trunkFailure} ∪ C_{j,k}`.

  No stability whatsoever is required below the cutoff: the two trees may be
  grown arbitrarily and diverge arbitrarily there.
-/

namespace BRTC.CART

section StableTrunk

variable {X ι node split : Type*}

/-- The chain of nodes occupied by observation `j` itself in the original
tree.  These are exactly the nodes of the original tree containing `j` that a
query can visit. -/
def jChain (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (j : ι) : ℕ → node :=
  queryPath descend chosen root (pos j)

/-- **Locality of the `j`-chain.**  If the query `x` reaches, at depth `t`, a
node still containing observation `j`, then up to depth `t` it has followed
exactly `j`'s own path. -/
theorem queryPath_eq_jChain_of_mem_idx
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (x : X)
    (hnest : ∀ v s y, idx (descend v s y) ⊆ idx v)
    (hroute : ∀ v s y a, a ∈ idx (descend v s y) → descend v s (pos a) = descend v s y) :
    ∀ t, j ∈ idx (queryPath descend chosen root x t) →
      ∀ u, u ≤ t → queryPath descend chosen root x u
        = jChain descend chosen root pos j u := by
  intro t
  induction t with
  | zero =>
      intro _ u hu
      interval_cases u
      rfl
  | succ t ih =>
      intro hmem u hu
      have hmem_t : j ∈ idx (queryPath descend chosen root x t) := by
        have := hnest (queryPath descend chosen root x t)
          (chosen t (queryPath descend chosen root x t)) x
        exact this (by simpa [queryPath_succ] using hmem)
      have ihu := ih hmem_t
      rcases Nat.lt_or_ge u (t + 1) with hlt | hge
      · exact ihu u (Nat.lt_succ_iff.mp hlt)
      · have hu' : u = t + 1 := le_antisymm hu hge
        subst hu'
        have hvt : queryPath descend chosen root x t
            = queryPath descend chosen root (pos j) t := ihu t le_rfl
        have hswap :
            descend (queryPath descend chosen root x t)
              (chosen t (queryPath descend chosen root x t)) (pos j)
              = descend (queryPath descend chosen root x t)
                  (chosen t (queryPath descend chosen root x t)) x :=
          hroute _ _ _ j (by simpa [queryPath_succ] using hmem)
        show queryPath descend chosen root x (t + 1)
          = queryPath descend chosen root (pos j) (t + 1)
        rw [queryPath_succ, queryPath_succ, ← hvt]
        exact hswap.symm

/-- The first depth at which the `j`-chain node contains at most `k`
observations, capped at the horizon `depth`. -/
def cutoffDepth (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ) : ℕ :=
  Nat.find (p := fun t => (idx (jChain descend chosen root pos j t)).card ≤ k ∨ depth ≤ t)
    ⟨depth, Or.inr le_rfl⟩

theorem cutoffDepth_spec
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ) :
    (idx (jChain descend chosen root pos j
        (cutoffDepth descend chosen root pos idx j k depth))).card ≤ k ∨
      depth ≤ cutoffDepth descend chosen root pos idx j k depth :=
  Nat.find_spec (p := fun t => (idx (jChain descend chosen root pos j t)).card ≤ k ∨ depth ≤ t)
    ⟨depth, Or.inr le_rfl⟩

theorem cutoffDepth_le_of_pred
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    {t : ℕ} (ht : (idx (jChain descend chosen root pos j t)).card ≤ k ∨ depth ≤ t) :
    cutoffDepth descend chosen root pos idx j k depth ≤ t :=
  Nat.find_le ht

theorem cutoffDepth_le_of_small
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    {t : ℕ} (ht : (idx (jChain descend chosen root pos j t)).card ≤ k) :
    cutoffDepth descend chosen root pos idx j k depth ≤ t :=
  cutoffDepth_le_of_pred descend chosen root pos idx j k depth (Or.inl ht)

/-- Above the cutoff the `j`-chain nodes are genuine trunk nodes: they contain
more than `k` observations (and the horizon has not been reached). -/
theorem trunk_of_lt_cutoffDepth
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    {t : ℕ} (ht : t < cutoffDepth descend chosen root pos idx j k depth) :
    k < (idx (jChain descend chosen root pos j t)).card ∧ t < depth := by
  constructor
  · by_contra h
    push_neg at h
    exact absurd (cutoffDepth_le_of_pred descend chosen root pos idx j k depth (Or.inl h))
      (not_le.mpr ht)
  · by_contra h
    push_neg at h
    exact absurd (cutoffDepth_le_of_pred descend chosen root pos idx j k depth (Or.inr h))
      (not_le.mpr ht)

/-- The cutoff cell `C_{j,k}`: the query cell of the first `j`-chain node with
at most `k` observations. -/
def cutoffCell (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ) : Set X :=
  queryCell descend chosen root depth
    (jChain descend chosen root pos j (cutoffDepth descend chosen root pos idx j k depth))

/-- **Trunk margin failure.**  Some `j`-chain node strictly above the cutoff has
empirical margin at most twice the certified one-response score wobble
`eta v`. -/
def trunkMarginFailure
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    (score : ℕ → node → split → ℝ) (eta : node → ℝ) : Prop :=
  ∃ t, t < cutoffDepth descend chosen root pos idx j k depth ∧
    ∃ i, i ≠ chosen t (jChain descend chosen root pos j t) ∧
      score t (jChain descend chosen root pos j t)
          (chosen t (jChain descend chosen root pos j t))
        ≤ score t (jChain descend chosen root pos j t) i
            + 2 * eta (jChain descend chosen root pos j t)

/-- The full trunk-failure event: either the response-tail event (on which the
wobble certificate `eta` fails) or a trunk margin failure. -/
def trunkFailure
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    (score : ℕ → node → split → ℝ) (eta : node → ℝ) (tail : Prop) : Prop :=
  tail ∨ trunkMarginFailure descend chosen root pos idx j k depth score eta

variable [DecidableEq split]

/-- **Split stability at a trunk node of the `j`-chain.**

Off the tail event and off the trunk margin-failure event, the two trees select
the same split at every `j`-chain node above the cutoff. -/
theorem chosen_eq_on_trunk
    (descend : node → split → X → node) (chosen chosen' : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    (score score' : ℕ → node → split → ℝ) (eta : node → ℝ) (tail : Prop)
    (heta : ∀ v, 0 ≤ eta v)
    (hwobble : ¬ tail → ∀ t v i, |score' t v i - score t v i| ≤ eta v)
    (hmax' : ∀ t v i, score' t v i ≤ score' t v (chosen' t v))
    (htail : ¬ tail)
    (hmf : ¬ trunkMarginFailure descend chosen root pos idx j k depth score eta)
    {t : ℕ} {v : node}
    (htlt : t < cutoffDepth descend chosen root pos idx j k depth)
    (hchain : v = jChain descend chosen root pos j t) :
    chosen t v = chosen' t v := by
  have hmargin : ∀ i, i ≠ chosen t v → score t v i + 2 * eta v < score t v (chosen t v) := by
    intro i hi
    by_contra hcon
    refine hmf ⟨t, htlt, i, ?_, ?_⟩
    · rw [← hchain]; exact hi
    · rw [← hchain]; exact not_lt.mp hcon
  exact (maximizer_eq_of_stable_strict_winner (score t v) (score' t v)
    (chosen t v) (chosen' t v) (eta v) (heta v)
    (fun i => hwobble htail t v i) hmargin (fun i => hmax' t v i)).symm

/-- **Trunk stability.**  Off the trunk-failure event the two trees make
identical decisions, for every query, at every depth up to the cutoff. -/
theorem trunk_paths_agree
    (descend : node → split → X → node) (chosen chosen' : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    (score score' : ℕ → node → split → ℝ) (eta : node → ℝ) (tail : Prop) (x : X)
    (hnest : ∀ v s y, idx (descend v s y) ⊆ idx v)
    (hroute : ∀ v s y a, a ∈ idx (descend v s y) → descend v s (pos a) = descend v s y)
    (hloc : ∀ t v, j ∉ idx v → chosen t v = chosen' t v)
    (heta : ∀ v, 0 ≤ eta v)
    (hwobble : ¬ tail → ∀ t v i, |score' t v i - score t v i| ≤ eta v)
    (hmax' : ∀ t v i, score' t v i ≤ score' t v (chosen' t v))
    (hfail : ¬ trunkFailure descend chosen root pos idx j k depth score eta tail) :
    ∀ t, t ≤ cutoffDepth descend chosen root pos idx j k depth →
      queryPath descend chosen root x t = queryPath descend chosen' root x t := by
  have htail : ¬ tail := fun h => hfail (Or.inl h)
  have hmf : ¬ trunkMarginFailure descend chosen root pos idx j k depth score eta :=
    fun h => hfail (Or.inr h)
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have htlt : t < cutoffDepth descend chosen root pos idx j k depth :=
        lt_of_lt_of_le (Nat.lt_succ_self t) ht
      have hprev := ih (le_of_lt htlt)
      set v := queryPath descend chosen root x t with hv
      have hsplit : chosen t v = chosen' t v := by
        by_cases hjv : j ∈ idx v
        · have hchain : v = jChain descend chosen root pos j t :=
            queryPath_eq_jChain_of_mem_idx descend chosen root pos idx j x hnest hroute
              t hjv t le_rfl
          exact chosen_eq_on_trunk descend chosen chosen' root pos idx j k depth score
            score' eta tail heta hwobble hmax' htail hmf htlt hchain
        · exact hloc t v hjv
      show queryPath descend chosen root x (t + 1)
        = queryPath descend chosen' root x (t + 1)
      rw [queryPath_succ, queryPath_succ, ← hprev, ← hv, hsplit]

/-- **Stable-trunk / arbitrary-fringe theorem.**

If the terminal leaf of a query changes when the single response `Y_j` is
replaced, then either the trunk fails (tail event, or an insufficient empirical
margin at some `j`-chain node above the cutoff), or the query lies in the
cutoff cell `C_{j,k}`.

Below the cutoff nothing at all is assumed: the two trees may be fully grown
and may diverge arbitrarily there. -/
theorem leafChange_subset_trunkFailure_union_cutoffCell
    (descend : node → split → X → node) (chosen chosen' : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    (score score' : ℕ → node → split → ℝ) (eta : node → ℝ) (tail : Prop)
    (hnest : ∀ v s y, idx (descend v s y) ⊆ idx v)
    (hroute : ∀ v s y a, a ∈ idx (descend v s y) → descend v s (pos a) = descend v s y)
    (hloc : ∀ t v, j ∉ idx v → chosen t v = chosen' t v)
    (heta : ∀ v, 0 ≤ eta v)
    (hwobble : ¬ tail → ∀ t v i, |score' t v i - score t v i| ≤ eta v)
    (hmax' : ∀ t v i, score' t v i ≤ score' t v (chosen' t v)) :
    {x : X | queryPath descend chosen root x depth
        ≠ queryPath descend chosen' root x depth}
      ⊆ {_x : X | trunkFailure descend chosen root pos idx j k depth score eta tail}
        ∪ cutoffCell descend chosen root pos idx j k depth := by
  intro x hx
  by_cases hfail : trunkFailure descend chosen root pos idx j k depth score eta tail
  · exact Or.inl hfail
  refine Or.inr ?_
  have htail : ¬ tail := fun h => hfail (Or.inl h)
  have hmf : ¬ trunkMarginFailure descend chosen root pos idx j k depth score eta :=
    fun h => hfail (Or.inr h)
  obtain ⟨t, v, ht, hpv, _hpv', _hcell, hjv, hdiff⟩ :=
    divergence_node_mem_idx descend chosen chosen' idx j root depth x hloc hx
  have hchain : ∀ u, u ≤ t → queryPath descend chosen root x u
      = jChain descend chosen root pos j u :=
    queryPath_eq_jChain_of_mem_idx descend chosen root pos idx j x hnest hroute t
      (by rw [hpv]; exact hjv)
  -- the divergence node cannot be a trunk node
  have hcut : cutoffDepth descend chosen root pos idx j k depth ≤ t := by
    by_contra hcon
    push_neg at hcon
    exact hdiff (chosen_eq_on_trunk descend chosen chosen' root pos idx j k depth score
      score' eta tail heta hwobble hmax' htail hmf hcon (by rw [← hpv]; exact hchain t le_rfl))
  -- hence the query passes through the cutoff node
  exact ⟨cutoffDepth descend chosen root pos idx j k depth,
    Nat.le_of_lt (lt_of_le_of_lt hcut ht), hchain _ hcut⟩

end StableTrunk

#print axioms queryPath_eq_jChain_of_mem_idx
#print axioms trunk_paths_agree
#print axioms leafChange_subset_trunkFailure_union_cutoffCell

end BRTC.CART
