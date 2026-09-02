import Mathlib
import BRTC.CART.QueryPath

/-!
# The mass-weighted CART margin budget

`BRTC.CART.QueryPath` proves the deterministic first-divergence principle

  `{x | leaf_Y(x) ≠ leaf_{Y'}(x)} ⊆ {tail} ∪ ⋃ v, ({bad_v} ∩ A_v(Y))`,

where `A_v(Y) = queryCell …` is the set of query points that actually reach the
internal node `v` of the **original** tree and
`bad_v = {M_v(Y) ≤ 2 η_v(Y,Y')}` is the margin-failure event at `v`.

This module turns that inclusion into a quantitative bound in which the cell
masses are **kept**: nothing is replaced by `1`.  The proof still uses a finite
union bound over bad cells, and the resulting budget can scale with the total
mass accumulated across levels.  The central object is the *mass-weighted margin
budget*

  `R(Y,Y') = Σ_{v ∈ V} μ_X(A_v(Y)) · 1{M_v(Y) ≤ 2 η_v(Y,Y')}`,

formalized as `BRTC.CART.marginBudget`.  Here `V` is a finite set of nodes that
contains every node the query can reach before the horizon (`hV` below); this
is the exact meaning of "the sum is over nodes of the original tree that can be
reached by the query".

## Contents

* `changed_subset_tail_union_finset_cell_inter_bad` — the QueryPath inclusion
  with the union taken over the finite reachable family `V`;
* `marginBudget` — `R(Y,Y')`;
* `measure_le_marginBudget_of_subset`, `measure_leafChange_le_tail_add_marginBudget`
  — Task 3, query layer, measure-theoretic form (no measurability hypothesis is
  needed at this layer, measures being monotone and subadditive on arbitrary
  sets);
* `finite_leafChange_mass_le_marginBudget` — Task 3, query layer, finite
  probability space form;
* `lintegral_leafChange_le_tail_add_expected_budget` — Task 3, sample layer,
  with the (single) measurability hypothesis explicit;
* `r_mass_le` — the resulting rate `r_n = P(tail) + sup E[R(Y,Y')]`.

No stability, no H2-shaped statement and no bound on the tree depth is assumed
anywhere.
-/

namespace BRTC.CART

open MeasureTheory

section Reachable

variable {X node split : Type*}

/-- **Task 2, finite-family form.**  If `V` contains every node reachable by a
query before the horizon, the first-divergence inclusion can be stated with the
union restricted to `V`. -/
theorem changed_subset_tail_union_finset_cell_inter_bad
    [DecidableEq split]
    (score score' : ℕ → node → split → ℝ) (chosen chosen' : ℕ → node → split)
    (descend : node → split → X → node) (root : node)
    (η : ℕ → ℝ) (depth : ℕ) (tail : Prop) (V : Finset node)
    (hV : ∀ (x : X) (t : ℕ), t < depth → queryPath descend chosen root x t ∈ V)
    (hη : ∀ t, 0 ≤ η t)
    (hwobble : ¬ tail → ∀ t v i, |score' t v i - score t v i| ≤ η t)
    (hmax' : ∀ t v i, score' t v i ≤ score' t v (chosen' t v)) :
    {x : X | queryPath descend chosen root x depth
        ≠ queryPath descend chosen' root x depth}
      ⊆ {_x : X | tail} ∪
        ⋃ v ∈ V, ({_x : X | marginFailNode score chosen η depth v} ∩
          queryCell descend chosen root depth v) := by
  intro x hx
  obtain ⟨t, v, ht, hpv, _hpv', hcell, hdiff⟩ :=
    exists_first_divergence_node descend chosen chosen' root depth x hx
  have hvV : v ∈ V := by
    have := hV x t ht
    rwa [hpv] at this
  rcases divergence_tail_or_marginFail score score' chosen chosen' η depth tail
      t v ht hη hwobble hmax' hdiff with htail | hbad
  · exact Or.inl htail
  · exact Or.inr (Set.mem_biUnion hvV ⟨hbad, hcell⟩)

end Reachable

section Budget

variable {X node : Type*} [MeasurableSpace X]

open scoped Classical in
/-- **The mass-weighted margin budget**

  `R(Y,Y') = Σ_{v ∈ V} μ_X(A_v(Y)) · 1{M_v(Y) ≤ 2 η_v(Y,Y')}`.

The cell masses `μ_X(A_v)` are genuinely present; replacing them by `1` gives
the crude union bound over the nodes, which this module avoids. -/
noncomputable def marginBudget (μX : Measure X) (V : Finset node)
    (cell : node → Set X) (bad : node → Prop) : ENNReal :=
  ∑ v ∈ V, if bad v then μX (cell v) else 0

/-- The budget is monotone in the family of bad nodes: a node contributes only
through its own cell mass. -/
theorem marginBudget_le_sum_mass (μX : Measure X) (V : Finset node)
    (cell : node → Set X) (bad : node → Prop) :
    marginBudget μX V cell bad ≤ ∑ v ∈ V, μX (cell v) := by
  classical
  unfold marginBudget
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases h : bad v <;> simp [h]

open scoped Classical in
/-- **Query layer, measure form, tail-free version.**  A set covered by the bad
cells has measure at most the mass-weighted margin budget. -/
theorem measure_le_marginBudget_of_subset (μX : Measure X)
    (V : Finset node) (cell : node → Set X) (bad : node → Prop) (chg : Set X)
    (hsub : chg ⊆ ⋃ v ∈ V, ({_x : X | bad v} ∩ cell v)) :
    μX chg ≤ marginBudget μX V cell bad := by
  classical
  calc μX chg ≤ μX (⋃ v ∈ V, ({_x : X | bad v} ∩ cell v)) := measure_mono hsub
    _ ≤ ∑ v ∈ V, μX ({_x : X | bad v} ∩ cell v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ V, (if bad v then μX (cell v) else 0) := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h : bad v
        · have hset : ({_x : X | bad v} ∩ cell v) = cell v := by
            ext x; simp [h]
          simp [h, hset]
        · have hset : ({_x : X | bad v} ∩ cell v) = (∅ : Set X) := by
            ext x; simp [h]
          simp [h, hset]
    _ = marginBudget μX V cell bad := rfl

open scoped Classical in
/-- **Task 3, query layer, measure-theoretic form.**

  `P_X(leaf_Y(X) ≠ leaf_{Y'}(X)) ≤ 1_tail + Σ_v μ_X(A_v(Y)) 1{bad_v}`.

No measurability hypothesis is needed: measures are monotone and countably
subadditive on arbitrary sets. -/
theorem measure_leafChange_le_tail_add_marginBudget (μX : Measure X)
    [IsProbabilityMeasure μX]
    (V : Finset node) (cell : node → Set X) (bad : node → Prop)
    (tail : Prop) (chg : Set X)
    (hsub : chg ⊆ {_x : X | tail} ∪ ⋃ v ∈ V, ({_x : X | bad v} ∩ cell v)) :
    μX chg ≤ (if tail then (1 : ENNReal) else 0) + marginBudget μX V cell bad := by
  classical
  by_cases htail : tail
  · rw [if_pos htail]
    exact le_trans prob_le_one le_self_add
  · rw [if_neg htail, zero_add]
    refine measure_le_marginBudget_of_subset μX V cell bad chg ?_
    intro x hx
    rcases hsub hx with h | h
    · exact absurd h htail
    · exact h

end Budget

section FiniteQuery

variable {X node : Type*}

open scoped Classical in
/-- **Task 3, query layer, finite probability space form.**

With a finite query space carrying the weights `q`,

  `Σ_x q x 1{x ∈ chg} ≤ 1_tail + Σ_{v ∈ V} 1{bad_v} · q(A_v)`.

Again the cell masses are kept; the bound is *not* a union bound over the tree
depth. -/
theorem finite_leafChange_mass_le_marginBudget [Fintype X]
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hsum : ∑ x, q x = 1)
    (V : Finset node) (cell : node → Set X) (bad : node → Prop)
    (tail : Prop) (chg : Set X)
    (hsub : chg ⊆ {_x : X | tail} ∪ ⋃ v ∈ V, ({_x : X | bad v} ∩ cell v)) :
    (∑ x, q x * if x ∈ chg then (1:ℝ) else 0)
      ≤ (if tail then (1:ℝ) else 0)
        + ∑ v ∈ V, (if bad v then ∑ x, q x * (if x ∈ cell v then (1:ℝ) else 0) else 0) := by
  classical
  have hterm_nonneg : ∀ v ∈ V,
      0 ≤ (if bad v then ∑ x, q x * (if x ∈ cell v then (1:ℝ) else 0) else 0) := by
    intro v _
    by_cases h : bad v
    · rw [if_pos h]
      exact Finset.sum_nonneg fun x _ => by
        by_cases hx : x ∈ cell v <;> simp [hx, hq x]
    · simp [h]
  have hbudget_nonneg :
      0 ≤ ∑ v ∈ V, (if bad v then ∑ x, q x * (if x ∈ cell v then (1:ℝ) else 0) else 0) :=
    Finset.sum_nonneg hterm_nonneg
  by_cases htail : tail
  · rw [if_pos htail]
    have hle : (∑ x, q x * if x ∈ chg then (1:ℝ) else 0) ≤ ∑ x, q x := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ chg <;> simp [hx, hq x]
    rw [hsum] at hle
    linarith
  · rw [if_neg htail, zero_add]
    -- pointwise: the indicator of `chg` is dominated by the sum of the bad-cell indicators
    have hpt : ∀ x, (q x * if x ∈ chg then (1:ℝ) else 0)
        ≤ ∑ v ∈ V, q x * (if bad v then (if x ∈ cell v then (1:ℝ) else 0) else 0) := by
      intro x
      by_cases hx : x ∈ chg
      · rcases hsub hx with h | h
        · exact absurd h htail
        · rw [Set.mem_iUnion₂] at h
          obtain ⟨v, hmem, hbv, hcv⟩ := h
          have hb : bad v := hbv
          have hsingle : q x * (if x ∈ chg then (1:ℝ) else 0)
              ≤ q x * (if bad v then (if x ∈ cell v then (1:ℝ) else 0) else 0) := by
            simp [hx, hb, hcv]
          refine hsingle.trans ?_
          refine Finset.single_le_sum (f := fun v =>
            q x * (if bad v then (if x ∈ cell v then (1:ℝ) else 0) else 0)) ?_ hmem
          intro w _
          by_cases hb : bad w
          · by_cases hc : x ∈ cell w <;> simp [hb, hc, hq x]
          · simp [hb]
      · have h0 : (q x * if x ∈ chg then (1:ℝ) else 0) = 0 := by simp [hx]
        rw [h0]
        refine Finset.sum_nonneg fun w _ => ?_
        by_cases hb : bad w
        · by_cases hc : x ∈ cell w <;> simp [hb, hc, hq x]
        · simp [hb]
    calc (∑ x, q x * if x ∈ chg then (1:ℝ) else 0)
        ≤ ∑ x, ∑ v ∈ V, q x * (if bad v then (if x ∈ cell v then (1:ℝ) else 0) else 0) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ v ∈ V, ∑ x, q x * (if bad v then (if x ∈ cell v then (1:ℝ) else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ v ∈ V, (if bad v then ∑ x, q x * (if x ∈ cell v then (1:ℝ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hb : bad v
          · simp [hb]
          · simp [hb]

end FiniteQuery

section SampleLayer

variable {X node Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

open scoped Classical in
/-- **Task 3, sample layer.**  Averaging over the remaining labels and the tree
randomization (law `ν` on the configuration space `Ω`):

  `P(leaf_Y(X) ≠ leaf_{Y'}(X)) ≤ P(tail) + E[R(Y,Y')]`.

The only measurability hypothesis needed is that the tail event is measurable;
the budget itself need not be assumed measurable, because the lower integral is
additive as soon as one summand is measurable. -/
theorem lintegral_leafChange_le_tail_add_expected_budget
    (μX : Measure X) [IsProbabilityMeasure μX] (ν : Measure Ω)
    (Tail : Set Ω) (V : Finset node)
    (cell : Ω → node → Set X) (bad : Ω → node → Prop) (chg : Ω → Set X)
    (hTail : MeasurableSet Tail)
    (hsub : ∀ ω, ω ∉ Tail →
      chg ω ⊆ ⋃ v ∈ V, ({_x : X | bad ω v} ∩ cell ω v)) :
    (∫⁻ ω, μX (chg ω) ∂ν)
      ≤ ν Tail + ∫⁻ ω, marginBudget μX V (cell ω) (bad ω) ∂ν := by
  classical
  have hpt : ∀ ω, μX (chg ω)
      ≤ Set.indicator Tail (1 : Ω → ENNReal) ω + marginBudget μX V (cell ω) (bad ω) := by
    intro ω
    by_cases hω : ω ∈ Tail
    · rw [Set.indicator_of_mem hω]
      simpa using le_trans (prob_le_one (μ := μX) (s := chg ω)) le_self_add
    · rw [(Set.indicator_eq_zero_iff_notMem ENNReal).mpr hω, zero_add]
      exact measure_le_marginBudget_of_subset μX V (cell ω) (bad ω) (chg ω) (hsub ω hω)
  calc (∫⁻ ω, μX (chg ω) ∂ν)
      ≤ ∫⁻ ω, (Set.indicator Tail (1 : Ω → ENNReal) ω
          + marginBudget μX V (cell ω) (bad ω)) ∂ν := lintegral_mono hpt
    _ = (∫⁻ ω, Set.indicator Tail (1 : Ω → ENNReal) ω ∂ν)
          + ∫⁻ ω, marginBudget μX V (cell ω) (bad ω) ∂ν :=
        lintegral_add_left (measurable_const.indicator hTail) _
    _ = ν Tail + ∫⁻ ω, marginBudget μX V (cell ω) (bad ω) ∂ν := by
        rw [lintegral_indicator_one hTail]

open scoped Classical in
/-- **The mass-weighted path bound `r_n`.**

  `r_n = P(tail) + sup_replacements E[R(Y,Y')]`,

here in the form: if the tail probability is at most `pTail` and the expected
mass-weighted margin budget is at most `rho`, then the probability that the
query leaf changes is at most `pTail + rho`.  Taking the supremum over
replacements on the right-hand side makes the bound uniform. -/
theorem r_mass_le
    (μX : Measure X) [IsProbabilityMeasure μX] (ν : Measure Ω)
    (Tail : Set Ω) (V : Finset node)
    (cell : Ω → node → Set X) (bad : Ω → node → Prop) (chg : Ω → Set X)
    (pTail rho : ENNReal)
    (hTail : MeasurableSet Tail)
    (hsub : ∀ ω, ω ∉ Tail →
      chg ω ⊆ ⋃ v ∈ V, ({_x : X | bad ω v} ∩ cell ω v))
    (hp : ν Tail ≤ pTail)
    (hr : (∫⁻ ω, marginBudget μX V (cell ω) (bad ω) ∂ν) ≤ rho) :
    (∫⁻ ω, μX (chg ω) ∂ν) ≤ pTail + rho :=
  le_trans
    (lintegral_leafChange_le_tail_add_expected_budget μX ν Tail V cell bad chg hTail hsub)
    (add_le_add hp hr)

end SampleLayer

#print axioms changed_subset_tail_union_finset_cell_inter_bad
#print axioms measure_le_marginBudget_of_subset
#print axioms measure_leafChange_le_tail_add_marginBudget
#print axioms finite_leafChange_mass_le_marginBudget
#print axioms lintegral_leafChange_le_tail_add_expected_budget
#print axioms r_mass_le

end BRTC.CART
