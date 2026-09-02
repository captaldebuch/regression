import Mathlib

/-!
# Deterministic weighted union bound over nodes of a path

If every "changed" outcome is witnessed by at least one bad node, then the
weighted mass of changed outcomes is at most the sum over nodes of the weighted
mass of that node being bad.  This is the deterministic layer used after
nodewise small-margin bounds have been established.
-/

namespace BRTC.CART

open scoped Classical in
/-- Weighted union bound: the mass of changed outcomes is at most the sum over
nodes of the mass of bad outcomes at that node. -/
theorem weighted_path_change_le_sum_bad_nodes
    {ω node : Type*} [Fintype ω] [Fintype node]
    (q : ω → ℝ)
    (changed : ω → Prop)
    (bad : node → ω → Prop)
    (hq : ∀ u, 0 ≤ q u)
    (hcover : ∀ u, changed u → ∃ v, bad v u) :
    (∑ u, q u * if changed u then 1 else 0)
    ≤
    ∑ v, ∑ u, q u * if bad v u then 1 else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : changed u
  · obtain ⟨v, hv⟩ := hcover u hu
    have hle : q u * (if changed u then (1:ℝ) else 0)
        ≤ q u * (if bad v u then (1:ℝ) else 0) := by
      simp [hu, hv]
    refine hle.trans ?_
    refine Finset.single_le_sum (f := fun v => q u * if bad v u then (1:ℝ) else 0)
      (fun v _ => ?_) (Finset.mem_univ v)
    by_cases hb : bad v u <;> simp [hb, hq u]
  · have : q u * (if changed u then (1:ℝ) else 0) = 0 := by simp [hu]
    rw [this]
    refine Finset.sum_nonneg fun v _ => ?_
    by_cases hb : bad v u <;> simp [hb, hq u]

open scoped Classical in
/-- Version with an explicit per-node bound `r v`. -/
theorem weighted_path_change_le_sum_node_bounds
    {ω node : Type*} [Fintype ω] [Fintype node]
    (q : ω → ℝ)
    (changed : ω → Prop)
    (bad : node → ω → Prop)
    (r : node → ℝ)
    (hq : ∀ u, 0 ≤ q u)
    (hcover : ∀ u, changed u → ∃ v, bad v u)
    (hbad : ∀ v,
      (∑ u, q u * if bad v u then 1 else 0) ≤ r v) :
    (∑ u, q u * if changed u then 1 else 0)
    ≤ ∑ v, r v := by
  classical
  refine (weighted_path_change_le_sum_bad_nodes q changed bad hq hcover).trans ?_
  exact Finset.sum_le_sum fun v _ => hbad v

#print axioms weighted_path_change_le_sum_bad_nodes
#print axioms weighted_path_change_le_sum_node_bounds

end BRTC.CART

