import Mathlib
import BRTC.CART.CutoffCellCoupling

/-!
# Replacing a pair of responses: the constant `C_pair`

SBV's H2.1 conditions on **two** responses `(Y_i, Y_j)`, so the relevant path
functional is the disagreement between the tree grown on `Y` and the tree grown
on `Y^{(i,j)}`.  We do the replacement sequentially,

  `Y  →  Y^{(i)}  →  Y^{(i,j)}`,

and combine the two one-replacement bounds.  Four points must be checked, and
all four are visible in the statements below.

1. **Can the same cutoff cell serve both replacements?**  No.  The first step
   uses the cutoff cell `C_{i,k}(Y)` of the *original* tree, the second uses
   `C_{j,k}(Y^{(i)})` of the *intermediate* tree.  These are different cells
   (see `BRTC/CART/TrunkCounterexamples.lean`, where they are disjoint).
2. **Must two cells be unioned?**  Yes; that is exactly `hpair` below, and it
   is where the factor `2` comes from.
3. **Is the second replacement evaluated in the intermediate tree?**  Yes: the
   second bound is applied with the intermediate configuration as its base
   point, i.e. with its own trunk-failure event `TF₂`, geometry event `G₂` and
   cutoff cell.
4. **Must the empirical margin condition hold for both trees?**  Yes: `TF₁`
   refers to the original tree and `TF₂` to the intermediate one; both enter
   the final bound.  Assuming the margin only for the original tree is *not*
   enough.

## Constant

`r_pair_le` gives

  `r_pair ≤ (β₁ + β₂) + (δ₁ + δ₂) + 2 m`,

hence, when the two trunk-failure and geometry probabilities and the cell-mass
bound are uniform,

  `r_pair ≤ 2 (β + δ + m)`,  i.e.  `C_pair = 2`.

The `2` is *derived* from the union of the two cutoff cells and the union of
the two failure events; it is not posited.  No smaller constant is available in
general: if the two cutoff cells are disjoint and each is charged, both terms
are attained.
-/

namespace BRTC.CART

open MeasureTheory

section Deterministic

variable {X node : Type*}

/-- Sequential replacement: a leaf change from the original to the doubly
replaced configuration forces a leaf change in one of the two steps. -/
theorem pairChange_subset_union (leaf leafMid leafPair : X → node) :
    {x | leaf x ≠ leafPair x}
      ⊆ {x | leaf x ≠ leafMid x} ∪ {x | leafMid x ≠ leafPair x} := by
  intro x hx
  by_cases h : leaf x = leafMid x
  · exact Or.inr fun h2 => hx (h.trans h2)
  · exact Or.inl h

end Deterministic

section Probabilistic

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- **Pair-replacement disagreement bound.**

`chgPair ω` is contained in the union of the two single-replacement change
sets; off `TF₁ ∪ TF₂` each of those is contained in its own cutoff cell, and on
`G₁ ∩ G₂` each cell has mass at most `m`. -/
theorem r_pair_le
    (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (TF₁ TF₂ G₁ G₂ : Set Ω)
    (cell₁ cell₂ chg₁ chg₂ chgPair : Ω → Set X) (m β₁ β₂ δ₁ δ₂ : ENNReal)
    (hTF₁ : MeasurableSet TF₁) (hTF₂ : MeasurableSet TF₂)
    (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    (hpair : ∀ ω, chgPair ω ⊆ chg₁ ω ∪ chg₂ ω)
    (hsub₁ : ∀ ω, ω ∉ TF₁ → chg₁ ω ⊆ cell₁ ω)
    (hsub₂ : ∀ ω, ω ∉ TF₂ → chg₂ ω ⊆ cell₂ ω)
    (hgood₁ : ∀ ω ∈ G₁, μX (cell₁ ω) ≤ m)
    (hgood₂ : ∀ ω ∈ G₂, μX (cell₂ ω) ≤ m)
    (hβ₁ : ν TF₁ ≤ β₁) (hβ₂ : ν TF₂ ≤ β₂)
    (hδ₁ : ν G₁ᶜ ≤ δ₁) (hδ₂ : ν G₂ᶜ ≤ δ₂) :
    (∫⁻ ω, μX (chgPair ω) ∂ν) ≤ (β₁ + β₂) + (δ₁ + δ₂) + 2 * m := by
  classical
  set E : Set Ω := TF₁ ∪ TF₂ ∪ G₁ᶜ ∪ G₂ᶜ with hE
  have hEmeas : MeasurableSet E := ((hTF₁.union hTF₂).union hG₁.compl).union hG₂.compl
  have hpt : ∀ ω, μX (chgPair ω) ≤ Set.indicator E (1 : Ω → ENNReal) ω + 2 * m := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      simpa using le_trans prob_le_one le_self_add
    · have h1 : ω ∉ TF₁ := fun h => hω (Or.inl (Or.inl (Or.inl h)))
      have h2 : ω ∉ TF₂ := fun h => hω (Or.inl (Or.inl (Or.inr h)))
      have h3 : ω ∈ G₁ := by
        by_contra h; exact hω (Or.inl (Or.inr h))
      have h4 : ω ∈ G₂ := by
        by_contra h; exact hω (Or.inr h)
      rw [(Set.indicator_eq_zero_iff_notMem ENNReal).mpr hω, zero_add]
      calc μX (chgPair ω) ≤ μX (cell₁ ω ∪ cell₂ ω) :=
            measure_mono ((hpair ω).trans (Set.union_subset_union (hsub₁ ω h1) (hsub₂ ω h2)))
        _ ≤ μX (cell₁ ω) + μX (cell₂ ω) := measure_union_le _ _
        _ ≤ m + m := add_le_add (hgood₁ ω h3) (hgood₂ ω h4)
        _ = 2 * m := by ring
  have hint : (∫⁻ ω, μX (chgPair ω) ∂ν) ≤ ν E + 2 * m := by
    calc (∫⁻ ω, μX (chgPair ω) ∂ν)
        ≤ ∫⁻ ω, (Set.indicator E (1 : Ω → ENNReal) ω + 2 * m) ∂ν := lintegral_mono hpt
      _ = (∫⁻ ω, Set.indicator E (1 : Ω → ENNReal) ω ∂ν) + ∫⁻ _ω, 2 * m ∂ν :=
          lintegral_add_left (measurable_const.indicator hEmeas) _
      _ = ν E + 2 * m := by
          rw [lintegral_indicator_one hEmeas, lintegral_const, measure_univ, mul_one]
  refine hint.trans ?_
  have hEle : ν E ≤ (β₁ + β₂) + (δ₁ + δ₂) := by
    calc ν E ≤ ν (TF₁ ∪ TF₂ ∪ G₁ᶜ) + ν G₂ᶜ := measure_union_le _ _
      _ ≤ (ν (TF₁ ∪ TF₂) + ν G₁ᶜ) + ν G₂ᶜ := by gcongr; exact measure_union_le _ _
      _ ≤ ((ν TF₁ + ν TF₂) + ν G₁ᶜ) + ν G₂ᶜ := by gcongr; exact measure_union_le _ _
      _ ≤ ((β₁ + β₂) + δ₁) + δ₂ := by gcongr
      _ = (β₁ + β₂) + (δ₁ + δ₂) := by rw [add_assoc]
  exact add_le_add hEle le_rfl

/-- **`C_pair = 2`.**  With uniform trunk-failure probability `β`, uniform
geometry-failure probability `δ` and uniform cutoff-cell mass bound `m`, the
pair-replacement disagreement is at most `2 (β + δ + m)`. -/
theorem r_pair_le_two_r_single
    (μX : Measure X) [IsProbabilityMeasure μX]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (TF₁ TF₂ G₁ G₂ : Set Ω)
    (cell₁ cell₂ chg₁ chg₂ chgPair : Ω → Set X) (m β δ : ENNReal)
    (hTF₁ : MeasurableSet TF₁) (hTF₂ : MeasurableSet TF₂)
    (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    (hpair : ∀ ω, chgPair ω ⊆ chg₁ ω ∪ chg₂ ω)
    (hsub₁ : ∀ ω, ω ∉ TF₁ → chg₁ ω ⊆ cell₁ ω)
    (hsub₂ : ∀ ω, ω ∉ TF₂ → chg₂ ω ⊆ cell₂ ω)
    (hgood₁ : ∀ ω ∈ G₁, μX (cell₁ ω) ≤ m)
    (hgood₂ : ∀ ω ∈ G₂, μX (cell₂ ω) ≤ m)
    (hβ₁ : ν TF₁ ≤ β) (hβ₂ : ν TF₂ ≤ β)
    (hδ₁ : ν G₁ᶜ ≤ δ) (hδ₂ : ν G₂ᶜ ≤ δ) :
    (∫⁻ ω, μX (chgPair ω) ∂ν) ≤ 2 * (β + δ + m) := by
  have h := r_pair_le μX ν TF₁ TF₂ G₁ G₂ cell₁ cell₂ chg₁ chg₂ chgPair m β β δ δ
    hTF₁ hTF₂ hG₁ hG₂ hpair hsub₁ hsub₂ hgood₁ hgood₂ hβ₁ hβ₂ hδ₁ hδ₂
  refine h.trans ?_
  rw [two_mul, two_mul]
  -- `(β + β) + (δ + δ) + (m + m) = (β + δ + m) + (β + δ + m)`
  ring_nf
  exact le_rfl

end Probabilistic

#print axioms pairChange_subset_union
#print axioms r_pair_le
#print axioms r_pair_le_two_r_single

end BRTC.CART
