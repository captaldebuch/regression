import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic
import BRTC.CART.PathUnionBound

/-!
# Measure-theoretic union bound over the nodes of a path

If the event that the path changes is covered by the union of the bad-node
events, then its measure is at most the sum of the measures of the bad-node
events, and hence at most the sum of any per-node upper bounds.

Everything is stated in `ℝ≥0∞`, so no finiteness assumption is needed.  This is
**only a union bound**: no independence of the bad-node events is assumed.
-/

namespace BRTC.CART

open MeasureTheory

/-- **Measure-theoretic union bound over nodes.** -/
theorem measure_path_change_le_sum_bad_nodes
    {Ω node : Type*}
    [MeasurableSpace Ω] [Fintype node]
    (μ : Measure Ω)
    (changed : Set Ω)
    (bad : node → Set Ω)
    (hchanged : MeasurableSet changed)
    (hbad : ∀ v, MeasurableSet (bad v))
    (hcover : changed ⊆ ⋃ v, bad v) :
    μ changed ≤ ∑ v, μ (bad v) :=
  le_trans (measure_mono hcover) (measure_iUnion_fintype_le μ bad)

/-- Version with explicit per-node upper bounds `r v` in `ℝ≥0∞`. -/
theorem measure_path_change_le_sum_node_bounds
    {Ω node : Type*}
    [MeasurableSpace Ω] [Fintype node]
    (μ : Measure Ω)
    (changed : Set Ω)
    (bad : node → Set Ω)
    (hchanged : MeasurableSet changed)
    (hbad : ∀ v, MeasurableSet (bad v))
    (hcover : changed ⊆ ⋃ v, bad v)
    (r : node → ENNReal)
    (hnode : ∀ v, μ (bad v) ≤ r v) :
    μ changed ≤ ∑ v, r v :=
  le_trans
    (measure_path_change_le_sum_bad_nodes μ changed bad hchanged hbad hcover)
    (Finset.sum_le_sum fun v _ => hnode v)

#print axioms measure_path_change_le_sum_bad_nodes
#print axioms measure_path_change_le_sum_node_bounds

end BRTC.CART

