import Mathlib
import BRTC.CART.ResponseReplacement
import BRTC.CART.ScorePerturbation
import BRTC.CART.QueryPath

/-!
# Locality of a single-response replacement for the CART criterion

This module proves, from the exact restricted-sum replacement lemmas of
`BRTC.CART.ResponseReplacement`, that replacing the response `Y_j` of a single
labelled observation cannot change **anything** at a node whose observation
index set does not contain `j`:

* `cartEmpiricalScore_replaceAt_of_not_mem`: every candidate CART score at such
  a node is unchanged (Lean-proved, no assumption);
* `cartChosenSplit_replaceAt_of_not_mem`: consequently the selected split is
  unchanged, for *any* deterministic selection rule `chooseSplit` that depends
  on the node only through its score vector (this is exactly what a
  deterministic tie-breaking rule is);
* `divergence_node_mem_idx`: therefore the first node at which the original and
  the replaced query paths select different splits necessarily contains
  observation `j`.

## The CART model used here

A node `v` carries a finite observation index set `idx v`.  A candidate split
`s` at `v` is described by the index set `leftIdx v s ⊆ idx v` of the
observations sent left; the remaining observations `idx v \ leftIdx v s` go
right.  The empirical CART variance-reduction score is the usual two-child
gain, written through child counts and child response sums
(`cartGainFromSums` of `BRTC.CART.ScorePerturbation`):

  `Ghat_v(s) = (nL nR / N²) (sumL/nL − sumR/nR)²`.

This is the standard CART squared-error criterion: maximising it is maximising
the two-group variance reduction (`two_child_variance_reduction_identity` in
`BRTC.CART.VarianceGain`).  Empirical midpoint thresholds, a feature
subsample, and any other admissibility restriction are encoded in the
*candidate index family* `leftIdx`, which is held fixed by the replacement
coupling: only the responses change.  This is assumption (A5) of the coupling:
covariates, admissible splits, subsample and all auxiliary randomness are held
fixed; the response vector is the only thing that moves.
-/

namespace BRTC.CART

section Locality

variable {ι node split : Type*} [DecidableEq ι]

/-- The empirical CART variance-reduction score of candidate split `s` at node
`v`, computed from the labelled responses `Y`. -/
noncomputable def cartEmpiricalScore
    (idx : node → Finset ι) (leftIdx : node → split → Finset ι)
    (Y : ι → ℝ) (v : node) (s : split) : ℝ :=
  cartGainFromSums
    ((leftIdx v s).card : ℝ)
    (((idx v) \ (leftIdx v s)).card : ℝ)
    ((idx v).card : ℝ)
    (restrictedSum (leftIdx v s) Y)
    (restrictedSum ((idx v) \ (leftIdx v s)) Y)

/-- **Locality lemma (Task: locality).**

If observation `j` does not belong to the observation index set of node `v`,
then replacing its response leaves *every* candidate CART score at `v`
unchanged.

This is proved from `restrictedSum_replaceAt_of_not_mem`; it is not assumed. -/
theorem cartEmpiricalScore_replaceAt_of_not_mem
    (idx : node → Finset ι) (leftIdx : node → split → Finset ι)
    (hleft : ∀ v s, leftIdx v s ⊆ idx v)
    (Y : ι → ℝ) (j : ι) (newValue : ℝ) (v : node) (s : split)
    (hj : j ∉ idx v) :
    cartEmpiricalScore idx leftIdx (replaceAt Y j newValue) v s
      = cartEmpiricalScore idx leftIdx Y v s := by
  have hjL : j ∉ leftIdx v s := fun h => hj (hleft v s h)
  have hjR : j ∉ (idx v) \ (leftIdx v s) := fun h => hj (Finset.mem_sdiff.mp h).1
  unfold cartEmpiricalScore
  rw [restrictedSum_replaceAt_of_not_mem _ _ _ _ hjL,
    restrictedSum_replaceAt_of_not_mem _ _ _ _ hjR]

/-- The whole score vector at a node not containing `j` is unchanged. -/
theorem cartEmpiricalScore_funext_replaceAt_of_not_mem
    (idx : node → Finset ι) (leftIdx : node → split → Finset ι)
    (hleft : ∀ v s, leftIdx v s ⊆ idx v)
    (Y : ι → ℝ) (j : ι) (newValue : ℝ) (v : node)
    (hj : j ∉ idx v) :
    (fun s => cartEmpiricalScore idx leftIdx (replaceAt Y j newValue) v s)
      = fun s => cartEmpiricalScore idx leftIdx Y v s :=
  funext fun s =>
    cartEmpiricalScore_replaceAt_of_not_mem idx leftIdx hleft Y j newValue v s hj

/-- The split selected at node `v`: a deterministic rule `chooseSplit` applied
to the node's score vector.  Any deterministic tie-breaking rule (lowest index,
leftmost threshold, …) is of this form, since it may look at the scores only. -/
noncomputable def cartChosenSplit
    (idx : node → Finset ι) (leftIdx : node → split → Finset ι)
    (chooseSplit : (split → ℝ) → split) (Y : ι → ℝ) (v : node) : split :=
  chooseSplit (fun s => cartEmpiricalScore idx leftIdx Y v s)

/-- **Locality of the selected split.**  A response replacement outside a node
leaves the split selected at that node unchanged — including its tie-breaking
outcome. -/
theorem cartChosenSplit_replaceAt_of_not_mem
    (idx : node → Finset ι) (leftIdx : node → split → Finset ι)
    (hleft : ∀ v s, leftIdx v s ⊆ idx v)
    (chooseSplit : (split → ℝ) → split)
    (Y : ι → ℝ) (j : ι) (newValue : ℝ) (v : node)
    (hj : j ∉ idx v) :
    cartChosenSplit idx leftIdx chooseSplit (replaceAt Y j newValue) v
      = cartChosenSplit idx leftIdx chooseSplit Y v := by
  unfold cartChosenSplit
  rw [cartEmpiricalScore_funext_replaceAt_of_not_mem idx leftIdx hleft Y j newValue v hj]

/-- **Locality of the descendant structure.**  Since the child of a node is a
function of the node and of the selected split (same covariates, same
admissible splits), a replacement outside the node also leaves every descendant
membership of that node unchanged. -/
theorem descend_replaceAt_of_not_mem
    {X : Type*}
    (idx : node → Finset ι) (leftIdx : node → split → Finset ι)
    (hleft : ∀ v s, leftIdx v s ⊆ idx v)
    (chooseSplit : (split → ℝ) → split)
    (descend : node → split → X → node)
    (Y : ι → ℝ) (j : ι) (newValue : ℝ) (v : node) (x : X)
    (hj : j ∉ idx v) :
    descend v (cartChosenSplit idx leftIdx chooseSplit (replaceAt Y j newValue) v) x
      = descend v (cartChosenSplit idx leftIdx chooseSplit Y v) x := by
  rw [cartChosenSplit_replaceAt_of_not_mem idx leftIdx hleft chooseSplit Y j
    newValue v hj]

end Locality

section DivergenceLocality

variable {X ι node split : Type*}

/-- **Only ancestors of `j` can be affected.**

If the two selection rules agree at every node not containing `j` (which is
what `cartChosenSplit_replaceAt_of_not_mem` provides), then the first node at
which the original and the replaced query paths select different splits
contains observation `j`, and the query reaches it. -/
theorem divergence_node_mem_idx
    (descend : node → split → X → node) (chosen chosen' : ℕ → node → split)
    (idx : node → Finset ι) (j : ι)
    (root : node) (depth : ℕ) (x : X)
    (hloc : ∀ t v, j ∉ idx v → chosen t v = chosen' t v)
    (hne : queryPath descend chosen root x depth
      ≠ queryPath descend chosen' root x depth) :
    ∃ t v, t < depth ∧
      queryPath descend chosen root x t = v ∧
      queryPath descend chosen' root x t = v ∧
      x ∈ queryCell descend chosen root depth v ∧
      j ∈ idx v ∧ chosen t v ≠ chosen' t v := by
  obtain ⟨t, v, ht, h1, h2, hcell, hdiff⟩ :=
    exists_first_divergence_node descend chosen chosen' root depth x hne
  refine ⟨t, v, ht, h1, h2, hcell, ?_, hdiff⟩
  by_contra hjv
  exact hdiff (hloc t v hjv)

end DivergenceLocality

#print axioms cartEmpiricalScore_replaceAt_of_not_mem
#print axioms cartChosenSplit_replaceAt_of_not_mem
#print axioms descend_replaceAt_of_not_mem
#print axioms divergence_node_mem_idx

end BRTC.CART
