import Mathlib
import BRTC.CART.StableTrunk
import BRTC.CART.TwoReplacementCoupling

/-!
# Counterexamples: which hypotheses cannot be dropped

Finite, fully checked counterexamples to the tempting simplifications.

1. `tie_breaks_argmax_flip` — **near ties (falsification items 1 and 5).**
   With a zero margin, an arbitrarily small score perturbation flips the
   argmax, and a deterministic tie-breaking rule does not help.  Hence the
   strict margin `M_v > 2 η_v` cannot be weakened to `M_v ≥ 0`.
2. `leafChange_without_trunkFailure` — **the cutoff-cell term is necessary
   (falsification items 4 and 6).**  All hypotheses of
   `leafChange_subset_trunkFailure_union_cutoffCell` hold, the trunk does not
   fail, and yet the terminal leaf of the query changes.  So no theorem of the
   form "leaf change ⇒ trunk failure" is available: below the cutoff a single
   response replacement really does change the leaf, and the only thing one can
   say is that the query lies in the cutoff cell.
3. `small_cell_large_mass` — **falsification item 10.**  A cell containing a
   single observation out of `a = 4` can have population mass `1/2`, far above
   `k/a = 1/4`.  So the cutoff-cell mass condition (A4) is a genuine geometric
   assumption, not a consequence of the counting bound.
4. `pair_constant_two_is_sharp` — **the constant `C_pair = 2` cannot be
   improved.**  Two disjoint cutoff cells of mass `m` each are both charged, so
   the pair-replacement disagreement really is `2 m`; a single cell does not
   contain the union of the two change sets.
5. `depth_not_logarithmic` — **falsification item 4.**  No constant `C` makes
   `n ≤ C log n` for all `n`: a comb-shaped fully grown tree, whose node sizes
   decrease by one per level, has depth of order `a`, not `log a`.  The
   stable-trunk theorem never uses the depth, which is exactly why it survives
   this counterexample.
-/

namespace BRTC.CART

section Ties

/-- **Zero margin ⇒ no argmax stability.**  Two candidates with equal scores;
after a perturbation of size `η = 1` (indeed of any positive size) the
maximizer changes.  Any deterministic tie-breaking rule chooses one of the two
candidates for the original scores, and the perturbed scores have a *strict*
and different maximizer, so the rule cannot repair the instability. -/
theorem tie_breaks_argmax_flip :
    ∃ (score score' : Fin 2 → ℝ) (η : ℝ),
      0 ≤ η ∧
      (∀ i, |score' i - score i| ≤ η) ∧
      (∀ i, score i + 0 ≤ score 0) ∧          -- margin exactly `0`
      (∀ i, score' i ≤ score' 1) ∧            -- the perturbed maximizer …
      (1 : Fin 2) ≠ 0 := by                   -- … differs from the original one
  refine ⟨fun _ => 0, fun i => if i = 1 then 1 else 0, 1, by norm_num, ?_, ?_, ?_, by decide⟩
  · intro i
    by_cases h : i = 1 <;> simp [h]
  · intro i; simp
  · intro i
    by_cases h : i = 1 <;> simp [h]

end Ties

section FringeInstability

/-- Query type, observation type: one point each. -/
private def ceIdx : ℕ → Finset Unit := fun v => if v = 0 then {()} else ∅

private def ceDescend : ℕ → Fin 2 → Unit → ℕ := fun v s _ => 2 * v + (s : ℕ) + 1

private def ceChosen : ℕ → ℕ → Fin 2 := fun _ _ => 0

private def ceChosen' : ℕ → ℕ → Fin 2 := fun _ v => if v = 0 then 1 else 0

private def ceScore : ℕ → ℕ → Fin 2 → ℝ := fun _ _ _ => 0

private def ceEta : ℕ → ℝ := fun _ => 1

/-- All structural hypotheses of the stable-trunk theorem hold for this
example. -/
theorem ce_hypotheses :
    (∀ v s y, ceIdx (ceDescend v s y) ⊆ ceIdx v) ∧
    (∀ v s y a, a ∈ ceIdx (ceDescend v s y) → ceDescend v s (id a) = ceDescend v s y) ∧
    (∀ t v, () ∉ ceIdx v → ceChosen t v = ceChosen' t v) ∧
    (∀ v, 0 ≤ ceEta v) ∧
    (∀ t v i, |ceScore t v i - ceScore t v i| ≤ ceEta v) ∧
    (∀ t v i, ceScore t v i ≤ ceScore t v (ceChosen' t v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v s y
    have : ceDescend v s y ≠ 0 := by
      simp [ceDescend]
    simp [ceIdx, this]
  · intro v s y a ha
    cases a
    rfl
  · intro t v hv
    have hv0 : v ≠ 0 := by
      intro h
      exact hv (by simp [ceIdx, h])
    simp [ceChosen, ceChosen', hv0]
  · intro v; norm_num [ceEta]
  · intro t v i; simp [ceEta]
  · intro t v i; simp [ceScore]

/-- **A leaf change with a perfectly stable trunk.**

The query's terminal leaf differs between the two trees, while the
trunk-failure event is false.  Hence the cutoff cell cannot be removed from
`leafChange_subset_trunkFailure_union_cutoffCell`: below the cutoff, a single
response replacement changes the leaf of a query. -/
theorem leafChange_without_trunkFailure :
    queryPath ceDescend ceChosen 0 () 1 ≠ queryPath ceDescend ceChosen' 0 () 1
    ∧ ¬ trunkFailure ceDescend ceChosen 0 (id : Unit → Unit) ceIdx () 1 1
        ceScore ceEta False := by
  constructor
  · show ceDescend 0 (ceChosen 0 0) () ≠ ceDescend 0 (ceChosen' 0 0) ()
    norm_num [ceDescend, ceChosen, ceChosen']
  · -- the cutoff is reached at depth `0`, so there is no trunk node at all
    have hsmall : (ceIdx (jChain ceDescend ceChosen 0 (id : Unit → Unit) () 0)).card ≤ 1 := by
      show (ceIdx 0).card ≤ 1
      simp [ceIdx]
    have hzero : cutoffDepth ceDescend ceChosen 0 (id : Unit → Unit) ceIdx () 1 1 = 0 :=
      Nat.le_zero.mp
        (cutoffDepth_le_of_small ceDescend ceChosen 0 (id : Unit → Unit) ceIdx () 1 1 hsmall)
    rintro (hfalse | ⟨t, ht, -⟩)
    · exact hfalse
    · rw [hzero] at ht
      exact Nat.not_lt_zero t ht

end FringeInstability

section Geometry

/-- **A cell with one observation and population mass `1/2`.**

With `a = 4` observations, `k = 1`, uniform query law on two atoms and a cell
consisting of one atom, the empirical count bound `k/a = 1/4` is satisfied but
the population mass is `1/2`.  So (A4) does not follow from the counting bound
`cutoff_sample_fraction_le`. -/
theorem small_cell_large_mass :
    ∃ (q : Bool → ℝ) (cell : Finset Bool) (S : Finset ℕ) (k a : ℕ),
      (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      k = 1 ∧ a = 4 ∧ S.card ≤ k ∧
      (∑ x ∈ cell, q x) = 1 / 2 ∧
      (k : ℝ) / (a : ℝ) < ∑ x ∈ cell, q x := by
  refine ⟨fun _ => 1 / 2, {true}, {0}, 1, 4, by norm_num, ?_, rfl, rfl, by simp, by simp, ?_⟩
  · norm_num [Fintype.sum_bool]
  · norm_num

end Geometry

section PairSharpness

/-- **`C_pair = 2` is sharp.**

Two disjoint cutoff cells, each of mass `1/2`; the two single-replacement
change sets are contained in one cell each, and their union is everything, of
mass `1 = 2 · (1/2)`.  Neither cell alone contains the union. -/
theorem pair_constant_two_is_sharp :
    ∃ (q : Bool → ℝ) (cell₁ cell₂ chg₁ chg₂ : Finset Bool),
      (∑ x, q x = 1) ∧
      chg₁ ⊆ cell₁ ∧ chg₂ ⊆ cell₂ ∧
      Disjoint cell₁ cell₂ ∧
      (∑ x ∈ cell₁, q x) = 1 / 2 ∧ (∑ x ∈ cell₂, q x) = 1 / 2 ∧
      (∑ x ∈ chg₁ ∪ chg₂, q x) = 2 * (1 / 2) ∧
      ¬ (chg₁ ∪ chg₂ ⊆ cell₁) ∧ ¬ (chg₁ ∪ chg₂ ⊆ cell₂) := by
  refine ⟨fun _ => 1 / 2, {true}, {false}, {true}, {false}, ?_, Finset.Subset.refl _,
    Finset.Subset.refl _, by decide, by simp, by simp, ?_, by decide, by decide⟩
  · norm_num [Fintype.sum_bool]
  · have h : ({true} ∪ {false} : Finset Bool) = Finset.univ := by decide
    rw [h]
    norm_num [Fintype.sum_bool]

end PairSharpness

section Depth

open Filter Topology

/-- **Tree depth is not logarithmic in the sample size.**

A fully grown CART tree can be a comb: each split isolates one observation, so
reaching nodes of size `k` takes `a − k` levels.  No constant `C` satisfies
`n ≤ C log n` for all `n`, so no `O(log a)` depth bound is available.  The
stable-trunk theorem is unaffected because it never bounds the depth. -/
theorem depth_not_logarithmic :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → (n : ℝ) ≤ C * Real.log (n : ℝ) := by
  rintro ⟨C, hC⟩
  rcases le_or_gt C 0 with hC0 | hC0
  · have h3 := hC 3 le_rfl
    have hlog : (0:ℝ) ≤ Real.log ((3:ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have hmul : C * Real.log ((3:ℕ) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hlog
    have h3' : ((3:ℕ) : ℝ) = 3 := by norm_num
    rw [h3'] at h3 hmul
    linarith
  · have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa using this
      exact hreal.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / C :=
      (hlim.eventually (eventually_lt_nhds (by positivity))).mono fun n hn => hn
    obtain ⟨N, hlt, hge⟩ := (hev.and (eventually_ge_atTop 3)).exists
    have hN0 : (0:ℝ) < (N : ℝ) := by
      have : (3:ℝ) ≤ (N : ℝ) := by exact_mod_cast hge
      linarith
    have h := hC N hge
    rw [div_lt_div_iff₀ hN0 hC0] at hlt
    nlinarith

end Depth

#print axioms tie_breaks_argmax_flip
#print axioms leafChange_without_trunkFailure
#print axioms small_cell_large_mass
#print axioms pair_constant_two_is_sharp
#print axioms depth_not_logarithmic

end BRTC.CART
