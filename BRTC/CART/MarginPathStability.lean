import Mathlib
import BRTC.CART.ArgmaxStability
import BRTC.CART.PathRecursion

/-!
# Path stability of a greedy splitting process under nodewise margins

We model an abstract finite-depth greedy splitting process:

* `node` is the type of states (the current node of the tree path);
* `split` is a finite type of candidate splits at a node;
* `score t v i` and `score' t v i` are the original and perturbed scores of
  candidate `i` at node `v` and depth `t`;
* `chosen t v` and `chosen' t v` are the selected splits for the two score
  functions;
* `next v i` is the deterministic next node reached from `v` by split `i`
  (the same function for both runs: the next state depends only on the current
  state and on the selected split).

The theorem `cart_path_stable_of_nodewise_margin` says: if at every *common*
node before the given depth (i) every candidate score changes by at most
`η t`, (ii) the original selected split beats every competitor by strictly more
than `2 * η t`, and (iii) both selected splits maximize their respective score
functions, then the two runs coincide at every time up to `depth`, and in
particular have the same terminal node.

Hypothesis (iii) is stated for both runs as requested; the proof only uses the
maximality of the *perturbed* selection `chosen'`, since the original selection
is already pinned down by the strict margin hypothesis (ii).

No probability is involved, and nothing is claimed about whether the margin
hypotheses hold for actual CART data.
-/

namespace BRTC.CART

/-- Deterministic path stability of a greedy splitting process under nodewise
score margins. -/
theorem cart_path_stable_of_nodewise_margin
    {node split : Type*} [Fintype split] [DecidableEq split]
    (depth : ℕ)
    (score score' : ℕ → node → split → ℝ)
    (chosen chosen' : ℕ → node → split)
    (next : node → split → node)
    (η : ℕ → ℝ)
    (s s' : ℕ → node)
    (hinitial : s 0 = s' 0)
    -- the next state depends only on the current state and the selected split
    (hstep : ∀ t, t < depth → s (t + 1) = next (s t) (chosen t (s t)))
    (hstep' : ∀ t, t < depth → s' (t + 1) = next (s' t) (chosen' t (s' t)))
    (hη : ∀ t, t < depth → 0 ≤ η t)
    -- (1) at every common node, every candidate score changes by at most `η t`
    (hpert : ∀ t, t < depth → s t = s' t →
      ∀ i, |score' t (s t) i - score t (s t) i| ≤ η t)
    -- (2) at every common node, the original selected split wins by more than `2 * η t`
    (hmargin : ∀ t, t < depth → s t = s' t →
      ∀ i, i ≠ chosen t (s t) →
        score t (s t) i + 2 * η t < score t (s t) (chosen t (s t)))
    -- (3) both selected splits maximize their respective score functions
    (hmax : ∀ t, t < depth → s t = s' t →
      ∀ i, score t (s t) i ≤ score t (s t) (chosen t (s t)))
    (hmax' : ∀ t, t < depth → s t = s' t →
      ∀ i, score' t (s' t) i ≤ score' t (s' t) (chosen' t (s' t))) :
    ∀ t, t ≤ depth → s t = s' t := by
  refine path_states_equal_of_actions_equal depth next s s'
    (fun t => chosen t (s t)) (fun t => chosen' t (s' t))
    hinitial hstep hstep' ?_
  intro t ht hst
  have hmax'' : ∀ i, score' t (s t) i ≤ score' t (s t) (chosen' t (s' t)) := by
    intro i
    rw [hst]
    exact hmax' t ht hst i
  exact
    (maximizer_eq_of_stable_strict_winner (score t (s t)) (score' t (s t))
      (chosen t (s t)) (chosen' t (s' t)) (η t) (hη t ht)
      (hpert t ht hst) (hmargin t ht hst) hmax'').symm

/-- Terminal-node form of `cart_path_stable_of_nodewise_margin`. -/
theorem cart_terminal_node_stable_of_nodewise_margin
    {node split : Type*} [Fintype split] [DecidableEq split]
    (depth : ℕ)
    (score score' : ℕ → node → split → ℝ)
    (chosen chosen' : ℕ → node → split)
    (next : node → split → node)
    (η : ℕ → ℝ)
    (s s' : ℕ → node)
    (hinitial : s 0 = s' 0)
    (hstep : ∀ t, t < depth → s (t + 1) = next (s t) (chosen t (s t)))
    (hstep' : ∀ t, t < depth → s' (t + 1) = next (s' t) (chosen' t (s' t)))
    (hη : ∀ t, t < depth → 0 ≤ η t)
    (hpert : ∀ t, t < depth → s t = s' t →
      ∀ i, |score' t (s t) i - score t (s t) i| ≤ η t)
    (hmargin : ∀ t, t < depth → s t = s' t →
      ∀ i, i ≠ chosen t (s t) →
        score t (s t) i + 2 * η t < score t (s t) (chosen t (s t)))
    (hmax : ∀ t, t < depth → s t = s' t →
      ∀ i, score t (s t) i ≤ score t (s t) (chosen t (s t)))
    (hmax' : ∀ t, t < depth → s t = s' t →
      ∀ i, score' t (s' t) i ≤ score' t (s' t) (chosen' t (s' t))) :
    s depth = s' depth :=
  cart_path_stable_of_nodewise_margin depth score score' chosen chosen' next η s s'
    hinitial hstep hstep' hη hpert hmargin hmax hmax' depth le_rfl

#print axioms cart_path_stable_of_nodewise_margin
#print axioms cart_terminal_node_stable_of_nodewise_margin

end BRTC.CART

