import BRTC.CART.MarginPathStability
import BRTC.CART.MeasurePathUnionBound

/-!
# Probabilistic assembly: path change ⊆ tail ∪ margin failures

We combine the deterministic nodewise-margin path theorem
(`cart_terminal_node_stable_of_nodewise_margin`) with the measure-theoretic
union bound.

The three events are:

* `changedEvent`: the original and perturbed terminal nodes differ;
* `tail`: the event on which the response bound needed for the score-wobble
  estimate fails (off this event, every candidate score moves by at most
  `η ω t`);
* `badMarginEvent v`: at some time before the depth the path visits node `v`
  and there the score margin of the selected split over some competitor is
  *not* larger than twice the certified perturbation bound `2 * η ω t`.

The deterministic theorem yields the inclusion

  `changedEvent ⊆ tail ∪ ⋃ v, badMarginEvent v`,

from which the union bound gives

  `μ changed ≤ μ tail + ∑ v, μ (badMargin v)`

and, when all `D` margin-failure events have probability at most `r`,

  `μ changed ≤ μ tail + D * r`.

Everything is in `ℝ≥0∞`; we never divide, never subtract and never convert to
real-valued probabilities, so no finiteness is required.  Monotonicity and
subadditivity of a measure hold for arbitrary sets, so no measurability
hypothesis is needed for the bounds below.  No independence is assumed.
-/

namespace BRTC.CART

open MeasureTheory

variable {Ω node split : Type*}

/-- The event that the terminal node of the perturbed run differs from that of
the original run. -/
def changedEvent (depth : ℕ) (s s' : Ω → ℕ → node) : Set Ω :=
  {ω | s ω depth ≠ s' ω depth}

/-- The event that at some time before `depth` the original path sits at node
`v` and the score margin there is not larger than twice the certified
perturbation bound. -/
def badMarginEvent (depth : ℕ)
    (score : Ω → ℕ → node → split → ℝ) (chosen : Ω → ℕ → node → split)
    (η : Ω → ℕ → ℝ) (s : Ω → ℕ → node) (v : node) : Set Ω :=
  {ω | ∃ t, t < depth ∧ s ω t = v ∧ ∃ i, i ≠ chosen ω t v ∧
        ¬ (score ω t v i + 2 * η ω t < score ω t v (chosen ω t v))}

section

variable [Fintype split] [DecidableEq split]

/-- **Deterministic covering of the path-change event.**

If, off the `tail` event, the score-wobble estimate holds at every common node,
and if both runs select maximizing splits, then a change of the terminal node
forces either the `tail` event or a margin failure at some node. -/
theorem changed_subset_tail_union_badMargin
    (depth : ℕ)
    (score score' : Ω → ℕ → node → split → ℝ)
    (chosen chosen' : Ω → ℕ → node → split)
    (next : node → split → node)
    (η : Ω → ℕ → ℝ)
    (s s' : Ω → ℕ → node)
    (tail : Set Ω)
    (hinitial : ∀ ω, s ω 0 = s' ω 0)
    (hstep : ∀ ω t, t < depth → s ω (t + 1) = next (s ω t) (chosen ω t (s ω t)))
    (hstep' : ∀ ω t, t < depth →
      s' ω (t + 1) = next (s' ω t) (chosen' ω t (s' ω t)))
    (hη : ∀ ω t, t < depth → 0 ≤ η ω t)
    (hwobble : ∀ ω, ω ∉ tail → ∀ t, t < depth → s ω t = s' ω t →
      ∀ i, |score' ω t (s ω t) i - score ω t (s ω t) i| ≤ η ω t)
    (hmax : ∀ ω t, t < depth →
      ∀ i, score ω t (s ω t) i ≤ score ω t (s ω t) (chosen ω t (s ω t)))
    (hmax' : ∀ ω t, t < depth →
      ∀ i, score' ω t (s' ω t) i ≤ score' ω t (s' ω t) (chosen' ω t (s' ω t))) :
    changedEvent depth s s'
      ⊆ tail ∪ ⋃ v, badMarginEvent depth score chosen η s v := by
  intro ω hω
  by_contra hnot
  rw [Set.mem_union] at hnot
  push_neg at hnot
  obtain ⟨htail, hbad⟩ := hnot
  have hbad' : ∀ v, ω ∉ badMarginEvent depth score chosen η s v := by
    intro v hv
    exact hbad (Set.mem_iUnion.mpr ⟨v, hv⟩)
  have hmargin : ∀ t, t < depth → s ω t = s' ω t →
      ∀ i, i ≠ chosen ω t (s ω t) →
        score ω t (s ω t) i + 2 * η ω t
          < score ω t (s ω t) (chosen ω t (s ω t)) := by
    intro t ht _ i hi
    by_contra hcon
    exact hbad' (s ω t) ⟨t, ht, rfl, i, hi, hcon⟩
  have hstable :=
    cart_terminal_node_stable_of_nodewise_margin depth (score ω) (score' ω)
      (chosen ω) (chosen' ω) next (η ω) (s ω) (s' ω)
      (hinitial ω) (hstep ω) (hstep' ω) (hη ω)
      (hwobble ω htail) hmargin (fun t ht _ => hmax ω t ht)
      (fun t ht _ => hmax' ω t ht)
  exact hω hstable

variable [MeasurableSpace Ω] [Fintype node]

/-- **Probabilistic path-failure decomposition.** -/
theorem measure_path_change_le_tail_add_margins
    (μ : Measure Ω)
    (depth : ℕ)
    (score score' : Ω → ℕ → node → split → ℝ)
    (chosen chosen' : Ω → ℕ → node → split)
    (next : node → split → node)
    (η : Ω → ℕ → ℝ)
    (s s' : Ω → ℕ → node)
    (tail : Set Ω)
    (hinitial : ∀ ω, s ω 0 = s' ω 0)
    (hstep : ∀ ω t, t < depth → s ω (t + 1) = next (s ω t) (chosen ω t (s ω t)))
    (hstep' : ∀ ω t, t < depth →
      s' ω (t + 1) = next (s' ω t) (chosen' ω t (s' ω t)))
    (hη : ∀ ω t, t < depth → 0 ≤ η ω t)
    (hwobble : ∀ ω, ω ∉ tail → ∀ t, t < depth → s ω t = s' ω t →
      ∀ i, |score' ω t (s ω t) i - score ω t (s ω t) i| ≤ η ω t)
    (hmax : ∀ ω t, t < depth →
      ∀ i, score ω t (s ω t) i ≤ score ω t (s ω t) (chosen ω t (s ω t)))
    (hmax' : ∀ ω t, t < depth →
      ∀ i, score' ω t (s' ω t) i ≤ score' ω t (s' ω t) (chosen' ω t (s' ω t))) :
    μ (changedEvent depth s s')
      ≤ μ tail + ∑ v, μ (badMarginEvent depth score chosen η s v) := by
  have hsub := changed_subset_tail_union_badMargin depth score score' chosen
    chosen' next η s s' tail hinitial hstep hstep' hη hwobble hmax hmax'
  calc μ (changedEvent depth s s')
      ≤ μ (tail ∪ ⋃ v, badMarginEvent depth score chosen η s v) :=
        measure_mono hsub
    _ ≤ μ tail + μ (⋃ v, badMarginEvent depth score chosen η s v) :=
        measure_union_le _ _
    _ ≤ μ tail + ∑ v, μ (badMarginEvent depth score chosen η s v) := by
        gcongr
        exact measure_iUnion_fintype_le μ _

end

/-- **Uniform version.**  If there are `D` possible path positions and every
margin-failure event has probability at most `r`, then the path-change event
has probability at most `μ tail + D * r`.  Stated in `ℝ≥0∞`. -/
theorem measure_path_change_le_tail_add_uniform
    [MeasurableSpace Ω] [Fintype split] [DecidableEq split]
    (μ : Measure Ω)
    (D depth : ℕ)
    (score score' : Ω → ℕ → Fin D → split → ℝ)
    (chosen chosen' : Ω → ℕ → Fin D → split)
    (next : Fin D → split → Fin D)
    (η : Ω → ℕ → ℝ)
    (s s' : Ω → ℕ → Fin D)
    (tail : Set Ω)
    (r : ENNReal)
    (hinitial : ∀ ω, s ω 0 = s' ω 0)
    (hstep : ∀ ω t, t < depth → s ω (t + 1) = next (s ω t) (chosen ω t (s ω t)))
    (hstep' : ∀ ω t, t < depth →
      s' ω (t + 1) = next (s' ω t) (chosen' ω t (s' ω t)))
    (hη : ∀ ω t, t < depth → 0 ≤ η ω t)
    (hwobble : ∀ ω, ω ∉ tail → ∀ t, t < depth → s ω t = s' ω t →
      ∀ i, |score' ω t (s ω t) i - score ω t (s ω t) i| ≤ η ω t)
    (hmax : ∀ ω t, t < depth →
      ∀ i, score ω t (s ω t) i ≤ score ω t (s ω t) (chosen ω t (s ω t)))
    (hmax' : ∀ ω t, t < depth →
      ∀ i, score' ω t (s' ω t) i ≤ score' ω t (s' ω t) (chosen' ω t (s' ω t)))
    (hbad : ∀ v, μ (badMarginEvent depth score chosen η s v) ≤ r) :
    μ (changedEvent depth s s') ≤ μ tail + (D : ENNReal) * r := by
  refine le_trans
    (measure_path_change_le_tail_add_margins μ depth score score' chosen chosen'
      next η s s' tail hinitial hstep hstep' hη hwobble hmax hmax') ?_
  have hsum : (∑ v, μ (badMarginEvent depth score chosen η s v))
      ≤ (D : ENNReal) * r := by
    calc (∑ v, μ (badMarginEvent depth score chosen η s v))
        ≤ ∑ _v : Fin D, r := Finset.sum_le_sum fun v _ => hbad v
      _ = (D : ENNReal) * r := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact add_le_add le_rfl hsum

#print axioms changed_subset_tail_union_badMargin
#print axioms measure_path_change_le_tail_add_margins
#print axioms measure_path_change_le_tail_add_uniform

end BRTC.CART

