import Mathlib
import BRTC.CART.StableTrunk

/-!
# From the stable-trunk inclusion to a one-replacement disagreement bound

`BRTC.CART.StableTrunk` gives the deterministic inclusion

  `{x | leaf_Y(x) ≠ leaf_{Y⁽ʲ⁾}(x)} ⊆ {trunkFailure} ∪ C_{j,k}`.

Here we integrate it.  Two layers:

1. **Query layer** (the query `X` is independent of the labelled sample, so it
   is integrated with its own law `μX`, the labelled sample being frozen):

   * `finite_leafChange_mass_le` — finite probability space version;
   * `measure_leafChange_le_indicator_add_cutoffMass` — measure version.
     No measurability hypothesis is needed at this layer: Mathlib measures are
     monotone and subadditive on *arbitrary* sets.

2. **Sample layer** (average over the labelled sample and the tree
   randomization, law `ν`):

   * `lintegral_leafChange_le_trunkFailure_add_cutoffMass`, with the
     measurability hypotheses made explicit (only measurability of the
     trunk-failure and geometry *events* is needed; the cell-mass map
     `ω ↦ μX (cell ω)` need not be assumed measurable, because the lower
     integral is additive as soon as one summand is measurable);
   * `lintegral_cutoffMass_le_of_geometry` — the cutoff-cell mass condition
     (A4) is used only on a geometry event `G` with `ν Gᶜ ≤ δ`;
   * `r_single_le` — the one-replacement disagreement bound

       `r_single ≤ β + δ + c_cell k / a`,

     where `β` bounds the probability of trunk failure and `δ` the probability
     that the geometry event fails.  All three terms are *probabilities of
     explicitly named events*; none of them is a stability assumption.

Everything is in `ℝ≥0∞`, so no finiteness or integrability side conditions are
needed beyond the stated measurability.

## Counting remark on the cutoff cell (falsification item 10)

`cutoffCell_contains_few_sample_points` records the one thing that *is*
automatic: the cutoff cell contains at most `k` observations of the labelled
sample.  It does **not** follow that its population mass is small — that is
exactly the content of the geometric assumption (A4), and the counterexample
`BRTC/CART/TrunkCounterexamples.lean` shows a cell with `k` sample points and
population mass `1/2`.  For *in-sample* query points the counting bound does
give an averaged statement (`cutoff_sample_fraction_le`), which is the
combinatorial shadow of (A4).
-/

namespace BRTC.CART

open MeasureTheory

section QueryLayer

variable {X : Type*}

open scoped Classical in
/-- **Finite-probability-space version.**  If the leaf-change set is contained
in the union of the (query-independent) trunk-failure event and the cutoff
cell, then its `q`-mass is at most `1_trunkFailure + q(C)`. -/
theorem finite_leafChange_mass_le [Fintype X]
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hsum : ∑ x, q x = 1)
    (TF : Prop) (cell chg : Set X)
    (hsub : chg ⊆ {_x : X | TF} ∪ cell) :
    (∑ x, q x * if x ∈ chg then 1 else 0)
      ≤ (if TF then (1 : ℝ) else 0) + ∑ x, q x * if x ∈ cell then 1 else 0 := by
  classical
  have hpt : ∀ x, (q x * if x ∈ chg then (1:ℝ) else 0)
      ≤ q x * (if TF then (1:ℝ) else 0) + q x * (if x ∈ cell then (1:ℝ) else 0) := by
    intro x
    by_cases hx : x ∈ chg
    · rcases hsub hx with hTF | hcell
      · have hTF' : TF := hTF
        by_cases hc : x ∈ cell <;> simp [hx, hTF', hc, hq x]
      · by_cases hT : TF <;> simp [hx, hcell, hT, hq x]
    · have h0 : (q x * if x ∈ chg then (1:ℝ) else 0) = 0 := by simp [hx]
      rw [h0]
      have h1 : 0 ≤ q x * (if TF then (1:ℝ) else 0) := by
        by_cases hT : TF <;> simp [hT, hq x]
      have h2 : 0 ≤ q x * (if x ∈ cell then (1:ℝ) else 0) := by
        by_cases hc : x ∈ cell <;> simp [hc, hq x]
      linarith
  calc (∑ x, q x * if x ∈ chg then (1:ℝ) else 0)
      ≤ ∑ x, (q x * (if TF then (1:ℝ) else 0) + q x * (if x ∈ cell then (1:ℝ) else 0)) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (if TF then (1:ℝ) else 0) + ∑ x, q x * (if x ∈ cell then (1:ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

variable [MeasurableSpace X]

open scoped Classical in
/-- **Measure-theoretic version.**  No measurability hypothesis is required:
measures are monotone and subadditive on arbitrary sets. -/
theorem measure_leafChange_le_indicator_add_cutoffMass
    (μX : Measure X) [IsProbabilityMeasure μX]
    (TF : Prop) (cell chg : Set X)
    (hsub : chg ⊆ {_x : X | TF} ∪ cell) :
    μX chg ≤ (if TF then (1 : ENNReal) else 0) + μX cell := by
  by_cases hTF : TF
  · rw [if_pos hTF]
    exact le_trans prob_le_one le_self_add
  · rw [if_neg hTF, zero_add]
    refine measure_mono ?_
    intro x hx
    rcases hsub hx with h | h
    · exact absurd h hTF
    · exact h

end QueryLayer

section SampleLayer

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- **Averaging over the labelled sample and the tree randomization.**

`chg ω` is the leaf-change set of the query for the labelled configuration `ω`,
`cell ω` the cutoff cell, and `TFset` the trunk-failure event.  Off `TFset` the
deterministic theorem gives `chg ω ⊆ cell ω`, which is the only hypothesis
used. -/
theorem lintegral_leafChange_le_trunkFailure_add_cutoffMass
    (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Ω)
    (TFset : Set Ω) (cell chg : Ω → Set X)
    (hTF : MeasurableSet TFset)
    (hsub : ∀ ω, ω ∉ TFset → chg ω ⊆ cell ω) :
    (∫⁻ ω, μX (chg ω) ∂ν) ≤ ν TFset + ∫⁻ ω, μX (cell ω) ∂ν := by
  have hpt : ∀ ω, μX (chg ω) ≤ Set.indicator TFset (1 : Ω → ENNReal) ω + μX (cell ω) := by
    intro ω
    by_cases hω : ω ∈ TFset
    · have h1 : μX (chg ω) ≤ 1 := prob_le_one
      rw [Set.indicator_of_mem hω]
      simpa using le_trans h1 le_self_add
    · rw [(Set.indicator_eq_zero_iff_notMem ENNReal).mpr hω, zero_add]
      exact measure_mono (hsub ω hω)
  calc (∫⁻ ω, μX (chg ω) ∂ν)
      ≤ ∫⁻ ω, (Set.indicator TFset (1 : Ω → ENNReal) ω + μX (cell ω)) ∂ν :=
        lintegral_mono hpt
    _ = (∫⁻ ω, Set.indicator TFset (1 : Ω → ENNReal) ω ∂ν)
          + ∫⁻ ω, μX (cell ω) ∂ν :=
        lintegral_add_left (measurable_const.indicator hTF) _
    _ = ν TFset + ∫⁻ ω, μX (cell ω) ∂ν := by
        rw [lintegral_indicator_one hTF]

/-- **The cutoff-cell mass condition (A4) is used only on a geometry event.**

If `μX (cell ω) ≤ m` for every `ω` in a geometry event `G`, then the average
cutoff-cell mass is at most `ν Gᶜ + m`. -/
theorem lintegral_cutoffMass_le_of_geometry
    (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (G : Set Ω) (cell : Ω → Set X) (m : ENNReal)
    (hG : MeasurableSet G)
    (hgood : ∀ ω ∈ G, μX (cell ω) ≤ m) :
    (∫⁻ ω, μX (cell ω) ∂ν) ≤ ν Gᶜ + m := by
  have hpt : ∀ ω, μX (cell ω) ≤ Set.indicator Gᶜ (1 : Ω → ENNReal) ω + m := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [(Set.indicator_eq_zero_iff_notMem ENNReal).mpr (by simpa using hω), zero_add]
      exact hgood ω hω
    · rw [Set.indicator_of_mem (by simpa using hω)]
      simpa using le_trans prob_le_one le_self_add
  calc (∫⁻ ω, μX (cell ω) ∂ν)
      ≤ ∫⁻ ω, (Set.indicator Gᶜ (1 : Ω → ENNReal) ω + m) ∂ν := lintegral_mono hpt
    _ = (∫⁻ ω, Set.indicator Gᶜ (1 : Ω → ENNReal) ω ∂ν) + ∫⁻ _ω, m ∂ν :=
        lintegral_add_left (measurable_const.indicator hG.compl) _
    _ = ν Gᶜ + m := by
        rw [lintegral_indicator_one hG.compl, lintegral_const, measure_univ, mul_one]

/-- **One-replacement disagreement bound.**

  `r_single ≤ β + δ + m`,

with `β = ν(trunk failure)`, `δ = ν(geometry failure)` and
`m = c_cell k / a` the cutoff-cell mass bound.  The maximum over the replaced
index `j` is *outside* this statement: the bound is proved for a fixed `j`, and
is uniform in `j` precisely when `β`, `δ` and `m` are. -/
theorem r_single_le
    (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (TFset G : Set Ω) (cell chg : Ω → Set X) (m β δ : ENNReal)
    (hTF : MeasurableSet TFset) (hG : MeasurableSet G)
    (hsub : ∀ ω, ω ∉ TFset → chg ω ⊆ cell ω)
    (hgood : ∀ ω ∈ G, μX (cell ω) ≤ m)
    (hβ : ν TFset ≤ β) (hδ : ν Gᶜ ≤ δ) :
    (∫⁻ ω, μX (chg ω) ∂ν) ≤ β + δ + m := by
  have h1 := lintegral_leafChange_le_trunkFailure_add_cutoffMass μX ν TFset cell chg
    hTF hsub
  have h2 := lintegral_cutoffMass_le_of_geometry μX ν G cell m hG hgood
  calc (∫⁻ ω, μX (chg ω) ∂ν) ≤ ν TFset + ∫⁻ ω, μX (cell ω) ∂ν := h1
    _ ≤ β + (ν Gᶜ + m) := add_le_add hβ h2
    _ ≤ β + (δ + m) := by gcongr
    _ = β + δ + m := by rw [add_assoc]

end SampleLayer

section Counting

variable {X ι node split : Type*}

/-- **What is automatic about the cutoff cell.**  Its node contains at most `k`
observations — provided the cutoff was actually reached before the horizon.
This is a purely combinatorial fact; it says nothing about the *population*
mass of the cell. -/
theorem cutoffCell_card_le
    (descend : node → split → X → node) (chosen : ℕ → node → split)
    (root : node) (pos : ι → X) (idx : node → Finset ι) (j : ι) (k depth : ℕ)
    (hreach : cutoffDepth descend chosen root pos idx j k depth < depth) :
    (idx (jChain descend chosen root pos j
      (cutoffDepth descend chosen root pos idx j k depth))).card ≤ k := by
  rcases cutoffDepth_spec descend chosen root pos idx j k depth with h | h
  · exact h
  · exact absurd hreach (not_lt.mpr h)

/-- **Combinatorial shadow of (A4) for in-sample query points.**  If the cutoff
cell contains at most `k` observations, then among any finite family of sample
indices at most `k` of them fall in it.  Averaged over a uniformly chosen index
this is a `k / a` bound; for a *fixed* index pair it is not, which is why (A4)
is an assumption and not a theorem. -/
theorem cutoff_sample_fraction_le [DecidableEq ι]
    (S T : Finset ι) (k : ℕ) (hS : S.card ≤ k) :
    (T.filter (fun i => i ∈ S)).card ≤ k :=
  le_trans (Finset.card_le_card (by intro i hi; exact (Finset.mem_filter.mp hi).2)) hS

end Counting

#print axioms finite_leafChange_mass_le
#print axioms measure_leafChange_le_indicator_add_cutoffMass
#print axioms lintegral_leafChange_le_trunkFailure_add_cutoffMass
#print axioms lintegral_cutoffMass_le_of_geometry
#print axioms r_single_le
#print axioms cutoffCell_card_le
#print axioms cutoff_sample_fraction_le

end BRTC.CART
