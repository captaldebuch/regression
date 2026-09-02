import Mathlib
import BRTC.CART.FiniteMcDiarmid
import BRTC.CART.SubtreeSeparation
import BRTC.CART.InSampleConnectionLocality
import BRTC.CART.PairReplacementConnectionLocality
import BRTC.CART.CriticalSubtreeBudget
import BRTC.CART.RelativeVCCutoffGeometry
import BRTC.CART.SBVFiniteConditioning
import BRTC.CART.SBVFiniteH2Quantity

/-!
# Finite-grid positive CART theorem for the exact SBV H2.1 quantity

This module closes the response-stability ("H2") channel of the
Scornet–Biau–Vert analysis in the finite-grid model.  It is **not** a CART
consistency theorem: cell shrinkage and coverage are separate geometric
requirements and are not addressed here.

## The quantity

The source quantity is

  `H_SBV = (E M)²`,  `M = max_{i ≠ j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|`,

with the maximum *inside* the expectation, the same response vector used for
all pairs, and the square *outside* the expectation.  It is `exactSbvH2` below,
built on the exact finite conditioning model of `BRTC.CART.SBVFiniteConditioning`
(`psiCond`, `psiMean`, `fullWeight`) and on `h2Max` of
`BRTC.CART.SBVFiniteH2Quantity`.  The weaker `E[M²]` envelope of that module is
also available and is recorded here as `exactSbvH2_le_expSqEnvelope`.

## What is proved

* `abs_connection_change_le_region`, `expected_connection_change_le_regionMass` —
  the **arbitrary-endpoint** locality theorem: the training endpoint is *not*
  assumed to lie in the affected region.  This strengthens
  `BRTC.CART.abs_connection_change_le_cutoff`.
* `sum_fixedPair_eq_pexp` — the conditional (pinned-pair) law of the response
  vector is a finite product law, so the McDiarmid inequality of
  `BRTC.CART.FiniteMcDiarmid` applies to it verbatim.
* `finiteGridCART_marginFailure_prob_le` — **(B)** the uniform margin-failure
  estimate `β ≤ 2 L exp(-k γ² / (1152 B⁴))`.
* `chosen_split_eq_of_small_deviation`, `splits_stable_off_marginFailure` —
  **(C)** every inspected split above the cutoff is unchanged under an arbitrary
  replacement of one bounded response, off the margin-failure event.
* `psiCond_osc_le_of_pair_locality` — **(D)** the two-replacement connection
  bound `|ψ_{i,j}(a,b) − ψ_{i,j}| ≤ 2 (β + δ + m)`.
* `finiteGridCART_exact_sbvH2_bound` — **(E)** `H_SBV ≤ 4 (β + δ + m)²` with
  `β = 2 L exp(-k γ² / (1152 B⁴))`.
* `finiteGridCART_exact_sbvH2_tendsto_zero` — **(F)** the asymptotic corollary,
  with the divergence hypothesis `k_n γ_n²/B_n⁴ → ∞` that the literal statement
  of (F) is missing; `exact_sbvH2_bound_not_tendsto_zero_without_divergence`
  is the smallest explicit counterexample to the literal statement.

## Constants: what the proof actually establishes

* `1152` is **valid**.  It is exactly the constant produced by the chain
  proved here: one response changes a node score of size `N ≥ k` by at most
  `c = 12 B²/N`, the variance proxy over the node is
  `∑ c_i² = N (12B²/N)² = 144 B⁴/N ≤ 144 B⁴/k`, the deviation threshold needed
  to protect a margin `γ` is `t = γ/2`, and the exponential-moment bound proved
  in `BRTC.CART.FiniteMcDiarmid` gives `exp(-t²/(2 V)) = exp(-k γ²/(1152 B⁴))`.
  With the sharper Hoeffding lemma (sub-Gaussian constant `c²/8` instead of
  `c²/2` for a variable of range `c`) the same argument gives `288` in place of
  `1152`; `1152` is therefore correct and conservative, and the module proves
  the `1152` form.
* In `m`: the region affected by a *pair* replacement is the union of the two
  cutoff cells (the cell of `X_i` and the cell of `X_j`).  The theorems below
  take `m` to be a bound for the population mass of that affected region.  If
  instead `m₀` bounds the mass of a *single* cutoff cell, then `m = 2 m₀` is the
  correct substitution — two distinct cutoff cells are disjoint and their masses
  must be summed (this is exactly the content of the existing falsification
  `BRTC.CART.masses_must_be_summed`).  `pairMass_le_two_cellMass` records the
  substitution.
* The conditional expected score in the margin hypothesis is conditional on the
  covariates, the two randomizations *and* the two pinned responses `(Y_i,Y_j)`
  of the SBV construction; this is the conditioning under which the quantity
  `ψ_{i,j}` itself is defined.  `pinnedMean_sub_mean_le` proves that pinning two
  coordinates moves an expected score by at most `2 c ≤ 24 B²/k`, so an
  unconditional margin `γ₀` yields a pinned margin `γ₀ − 48 B²/k`, which is
  positive exactly under the standing hypothesis `48 B²/k < γ₀`.

## Modules reused

`BRTC.CART.SubtreeSeparation`, `BRTC.CART.InSampleConnectionLocality`,
`BRTC.CART.PairReplacementConnectionLocality`, `BRTC.CART.CriticalSubtreeBudget`,
`BRTC.CART.RelativeVCCutoffGeometry`, `BRTC.CART.SBVFiniteConditioning`,
`BRTC.CART.SBVFiniteH2Quantity`, together with
the new `BRTC.CART.FiniteMcDiarmid`.  (The modules `BRTC.CART.CARTScoreStability`
and `BRTC.CART.CARTStability` named in the request do not exist in this project;
the score-stability facts needed here — the argmax stability step and the
`12 B²/N` one-response wobble — are available as
`BRTC.CART.chosen_split_stable_of_margin_gt_threshold`,
`BRTC.CART.maximizer_eq_of_stable_strict_winner` and
`BRTC.CART.cartGain_left_wobble_le` / `cartGain_right_wobble_le`, and the
argmax step is re-proved here in the exact form needed.)
-/

namespace BRTC.CART.FiniteGrid

open Finset
open scoped Classical
open BRTC.CART
open BRTC.CART.SBVExact
open BRTC.CART.FiniteMcDiarmid

/-! ## 1.  Arbitrary-endpoint connection locality -/

section Locality

variable {X leafLabel : Type*}

/-- **Arbitrary-endpoint subtree locality.**

If two trees agree outside a region `S`, and if in each tree no terminal leaf
straddles the boundary of `S` (`LeafSubset`), then the connection indicator of a
query `x` with *any* fixed endpoint `xi` can change only when `x ∈ S`.

Unlike `BRTC.CART.abs_connection_change_le_cutoff` this does **not** assume
`S xi`: if the endpoint lies outside `S` both trees give it the same leaf, and
the query outside `S` also keeps its leaf, so the indicator is unchanged. -/
theorem abs_connection_change_le_region (L L' : X → leafLabel) (S : X → Prop)
    (hout : ∀ x, ¬ S x → L x = L' x)
    (hsep : LeafSubset L S) (hsep' : LeafSubset L' S) (xi x : X) :
    |(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)|
      ≤ if S x then (1:ℝ) else 0 := by
  by_cases hSx : S x
  · rw [if_pos hSx, abs_le]
    constructor <;> (split <;> split <;> norm_num)
  · rw [if_neg hSx]
    by_cases hSxi : S xi
    · have h1 : L x ≠ L xi := fun h => hSx (hsep xi x hSxi h.symm)
      have h2 : L' x ≠ L' xi := fun h => hSx (hsep' xi x hSxi h.symm)
      rw [if_neg h1, if_neg h2]; norm_num
    · have hx := hout x hSx
      have hxi := hout xi hSxi
      rw [hx, hxi]
      simp

variable [Fintype X]

/-- The query-integrated form of `abs_connection_change_le_region`: the expected
change of the connection indicator is at most the population mass of the
affected region, for an arbitrary training endpoint. -/
theorem expected_connection_change_le_regionMass (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (L L' : X → leafLabel) (S : X → Prop)
    (hout : ∀ x, ¬ S x → L x = L' x)
    (hsep : LeafSubset L S) (hsep' : LeafSubset L' S) (xi : X) :
    ∑ x, muX x * |connInd L x xi - connInd L' x xi| ≤ cellMass muX S := by
  refine Finset.sum_le_sum fun x _ => ?_
  exact mul_le_mul_of_nonneg_left
    (abs_connection_change_le_region L L' S hout hsep hsep' xi x) (hmu x)

/-- If the affected region of a pair replacement is covered by two cutoff cells
of mass at most `m₀`, its mass is at most `2 m₀`.  This is the substitution
`m = 2 m₀` discussed in the module docstring. -/
theorem pairMass_le_two_cellMass (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (S C₁ C₂ : X → Prop) (hcover : ∀ x, S x → C₁ x ∨ C₂ x)
    (m₀ : ℝ) (h₁ : cellMass muX C₁ ≤ m₀) (h₂ : cellMass muX C₂ ≤ m₀) :
    cellMass muX S ≤ 2 * m₀ := by
  have hpt : ∀ x ∈ (univ : Finset X), muX x * (if S x then (1:ℝ) else 0)
      ≤ muX x * (if C₁ x then (1:ℝ) else 0) + muX x * (if C₂ x then (1:ℝ) else 0) := by
    intro x _
    have hn1 : 0 ≤ muX x * (if C₁ x then (1:ℝ) else 0) :=
      mul_nonneg (hmu x) (by split <;> norm_num)
    have hn2 : 0 ≤ muX x * (if C₂ x then (1:ℝ) else 0) :=
      mul_nonneg (hmu x) (by split <;> norm_num)
    by_cases hS : S x
    · rw [if_pos hS, mul_one]
      rcases hcover x hS with h | h
      · rw [if_pos h, mul_one] at hn1 ⊢; linarith
      · rw [if_pos h, mul_one] at hn2 ⊢; linarith
    · rw [if_neg hS, mul_zero]; linarith
  calc cellMass muX S ≤ ∑ x, (muX x * (if C₁ x then (1:ℝ) else 0)
          + muX x * (if C₂ x then (1:ℝ) else 0)) := Finset.sum_le_sum hpt
    _ = cellMass muX C₁ + cellMass muX C₂ := Finset.sum_add_distrib
    _ ≤ 2 * m₀ := by linarith

end Locality

/-! ## 2.  The pinned-pair conditional law is a finite product law -/

section PinnedLaw

variable {base resp : Type*} [Fintype resp] [DecidableEq resp] {n : ℕ}

/-- The conditional law of the whole response vector given `Y_i = yi` and
`Y_j = yj`: the coordinate laws with the two pinned coordinates replaced by
Dirac masses.  It is again a product law, so the bounded-differences inequality
applies to it verbatim. -/
noncomputable def pinLaw (w : base → Fin n → resp → ℝ) (b : base) (i j : Fin n) (yi yj : resp) :
    Fin n → resp → ℝ :=
  fun k r => if k = i then (if r = yi then (1:ℝ) else 0)
    else if k = j then (if r = yj then (1:ℝ) else 0) else w b k r

omit [Fintype resp] in
lemma pinLaw_nonneg (w : base → Fin n → resp → ℝ) (b : base) (i j : Fin n) (yi yj : resp)
    (hwnn : ∀ k r, 0 ≤ w b k r) : ∀ k r, 0 ≤ pinLaw w b i j yi yj k r := by
  intro k r
  unfold pinLaw
  split
  · split <;> norm_num
  · split
    · split <;> norm_num
    · exact hwnn k r

lemma pinLaw_sum (w : base → Fin n → resp → ℝ) (b : base) (i j : Fin n) (yi yj : resp)
    (hw : ∀ k, ∑ r, w b k r = 1) : ∀ k, ∑ r, pinLaw w b i j yi yj k r = 1 := by
  intro k
  unfold pinLaw
  by_cases hk : k = i
  · simp [hk]
  · by_cases hk2 : k = j
    · simp [hk2]
    · simp [hk, hk2, hw k]

lemma prodWeight_pinLaw (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n} (hij : i ≠ j)
    (yi yj : resp) (y : Fin n → resp) :
    prodWeight (pinLaw w b i j yi yj) y
      = if y ∈ fixedPair i j yi yj then restWeight w b i j y else 0 := by
  by_cases hy : y ∈ fixedPair i j yi yj
  · rw [if_pos hy]
    rw [mem_fixedPair] at hy
    rw [prodWeight, restWeight_eq_prod w b y]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold pinLaw
    by_cases hk : k = i
    · subst hk; simp [hy.1]
    · by_cases hk2 : k = j
      · subst hk2; simp [hk, hy.2]
      · simp [hk, hk2]
  · rw [if_neg hy]
    rw [mem_fixedPair, not_and_or] at hy
    rw [prodWeight]
    rcases hy with h | h
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold pinLaw; simp [h]
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold pinLaw; simp [Ne.symm hij, h]

/-- **The pinned-pair conditional expectation is a product-law expectation.**
Every `restWeight`-sum over the pinned fibre `fixedPair i j yi yj` is the
expectation of the same function under the product law `pinLaw`. -/
theorem sum_fixedPair_eq_pexp (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (yi yj : resp) (F : (Fin n → resp) → ℝ) :
    ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * F y
      = pexp (pinLaw w b i j yi yj) F := by
  rw [pexp]
  rw [Finset.sum_congr rfl (fun y (_ : y ∈ (univ : Finset (Fin n → resp))) =>
    congrArg (fun t => t * F y) (prodWeight_pinLaw w b hij yi yj y))]
  symm
  calc ∑ y, (if y ∈ fixedPair i j yi yj then restWeight w b i j y else 0) * F y
      = ∑ y, (if y ∈ fixedPair i j yi yj then restWeight w b i j y * F y else 0) :=
        Finset.sum_congr rfl fun y _ => by split <;> simp
    _ = ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * F y := by
        rw [Finset.sum_ite_mem]; simp

end PinnedLaw

/-! ## 3.  The margin-failure event and its probability -/

section MarginFailure

variable {resp : Type*} [Fintype resp] [DecidableEq resp] {n : ℕ}
variable {idx : Type*} [DecidableEq idx]

private lemma sum_biUnion_le_sum {α : Type*} [DecidableEq α] (P : Finset idx)
    (S : idx → Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ P.biUnion S, g a ≤ ∑ v ∈ P, ∑ a ∈ S v, g a := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | insert v P hv ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hv]
      have h1 : ∑ a ∈ S v ∪ P.biUnion S, g a ≤ (∑ a ∈ S v, g a) + ∑ a ∈ P.biUnion S, g a := by
        have h2 := Finset.sum_union_inter (s₁ := S v) (s₂ := P.biUnion S) (f := g)
        have h3 : 0 ≤ ∑ a ∈ S v ∩ P.biUnion S, g a := Finset.sum_nonneg fun a _ => hg a
        linarith
      linarith

/-- Union bound over a finite family of events. -/
lemma sum_filter_exists_le (P : Finset idx) (Q : idx → (Fin n → resp) → Prop)
    (g : (Fin n → resp) → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ univ.filter (fun y => ∃ vs ∈ P, Q vs y), g y
      ≤ ∑ vs ∈ P, ∑ y ∈ univ.filter (fun y => Q vs y), g y := by
  classical
  have hsub : univ.filter (fun y => ∃ vs ∈ P, Q vs y)
      ⊆ P.biUnion (fun vs => univ.filter (fun y => Q vs y)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨vs, hvs, hQ⟩ := hy.2
    exact Finset.mem_biUnion.mpr ⟨vs, hvs, Finset.mem_filter.mpr ⟨mem_univ _, hQ⟩⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hg y) ?_
  exact sum_biUnion_le_sum P _ g hg

/-- **(B)  Uniform margin-failure estimate.**

`insp` is the complete covariate-measurable family of node/split pairs that may
be inspected above the cutoff, of cardinality at most `L`.  Each score has
one-response wobble `cdiff vs i` with variance proxy `∑ (cdiff vs i)² ≤ 144 B⁴/k`
— the value produced by the verified `12 B²/N` wobble at a node of size `N ≥ k`
(see `nodeVarianceProxy_le`).  Then the probability that *some* inspected score
deviates from its conditional expectation by `γ/2` or more is at most

  `β = 2 L exp(-k γ² / (1152 B⁴))`.

The concentration input is the bounded-differences inequality proved in
`BRTC.CART.FiniteMcDiarmid`; nothing is assumed. -/
theorem finiteGridCART_marginFailure_prob_le (p : Fin n → resp → ℝ)
    (hp : ∀ i r, 0 ≤ p i r) (hp1 : ∀ i, ∑ r, p i r = 1)
    (insp : Finset idx) (Lc : ℝ) (hcard : (insp.card : ℝ) ≤ Lc)
    (score : idx → (Fin n → resp) → ℝ) (cdiff : idx → Fin n → ℝ)
    (hc0 : ∀ vs i, 0 ≤ cdiff vs i)
    (hbd : ∀ vs ∈ insp, ∀ (i : Fin n) (y : Fin n → resp) (r : resp),
      |score vs y - score vs (Function.update y i r)| ≤ cdiff vs i)
    (B k gamma : ℝ) (hB : 0 < B) (hk : 0 < k) (hgamma : 0 ≤ gamma)
    (hvar : ∀ vs ∈ insp, ∑ i, (cdiff vs i)^2 ≤ 144 * B^4 / k) :
    ∑ y ∈ univ.filter (fun y => ∃ vs ∈ insp, gamma/2 ≤ |score vs y - pexp p (score vs)|),
        prodWeight p y
      ≤ 2 * Lc * Real.exp (-(k * gamma^2) / (1152 * B^4)) := by
  classical
  have hV0 : (0:ℝ) < 144 * B^4 / k := by positivity
  have hexp : ∀ vs ∈ insp,
      ∑ y ∈ univ.filter (fun y => gamma/2 ≤ |score vs y - pexp p (score vs)|), prodWeight p y
        ≤ 2 * Real.exp (-(k * gamma^2) / (1152 * B^4)) := by
    intro vs hvs
    have h := measure_two_sided_tail_le p hp hp1 (score vs) (cdiff vs) (hc0 vs)
      (hbd vs hvs) (144 * B^4 / k) hV0 (hvar vs hvs) (gamma/2) (by linarith)
    have hcst : -((gamma/2)^2) / (2 * (144 * B^4 / k)) = -(k * gamma^2) / (1152 * B^4) := by
      have hB4 : B^4 ≠ 0 := by positivity
      field_simp
      ring
    rwa [hcst] at h
  have hstep := sum_filter_exists_le (n := n) insp
    (fun vs y => gamma/2 ≤ |score vs y - pexp p (score vs)|)
    (fun y => prodWeight p y) (fun y => prodWeight_nonneg hp y)
  refine hstep.trans ?_
  have hsum : ∑ vs ∈ insp,
      ∑ y ∈ univ.filter (fun y => gamma/2 ≤ |score vs y - pexp p (score vs)|), prodWeight p y
      ≤ ∑ _vs ∈ insp, 2 * Real.exp (-(k * gamma^2) / (1152 * B^4)) :=
    Finset.sum_le_sum hexp
  refine hsum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hnn : (0:ℝ) ≤ 2 * Real.exp (-(k * gamma^2) / (1152 * B^4)) := by positivity
  calc (insp.card : ℝ) * (2 * Real.exp (-(k * gamma^2) / (1152 * B^4)))
      ≤ Lc * (2 * Real.exp (-(k * gamma^2) / (1152 * B^4))) :=
        mul_le_mul_of_nonneg_right hcard hnn
    _ = 2 * Lc * Real.exp (-(k * gamma^2) / (1152 * B^4)) := by ring

/-- The variance proxy of a node score.  If one response changes the score of a
node containing `N ≥ k` observations by at most `12 B²/N`, and observations
outside the node do not affect it at all, the variance proxy is
`N · (12 B²/N)² = 144 B⁴/N ≤ 144 B⁴/k`.  This is the arithmetic behind the
constant `1152`. -/
lemma nodeVarianceProxy_le (inNode : Finset (Fin n)) (B N k : ℝ)
    (hN : (inNode.card : ℝ) = N) (hk : 0 < k) (hkN : k ≤ N)
    (cdiff : Fin n → ℝ)
    (hin : ∀ i ∈ inNode, cdiff i = 12 * B^2 / N)
    (hout : ∀ i ∉ inNode, cdiff i = 0) :
    ∑ i, (cdiff i)^2 ≤ 144 * B^4 / k := by
  have hNpos : 0 < N := lt_of_lt_of_le hk hkN
  have hsplit : ∑ i, (cdiff i)^2 = ∑ i ∈ inNode, (cdiff i)^2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    rw [hout i hi]; ring
  rw [hsplit, Finset.sum_congr rfl (fun i hi => by rw [hin i hi]), Finset.sum_const,
    nsmul_eq_mul, hN]
  have hval : N * (12 * B^2 / N)^2 = 144 * B^4 / N := by
    field_simp; ring
  rw [hval]
  apply div_le_div_of_nonneg_left (by positivity) hk hkN

end MarginFailure

/-! ## 4.  Stability of the chosen splits above the cutoff -/

section ArgmaxStability

variable {splitT nodeIdx : Type*} [DecidableEq splitT]

/-- **The argmax step.**  If the conditional expected score `pm` has a unique
maximizer `sstar`, separated from every competitor by `γ`, and if every
empirical score is within `γ/2` of its expectation, then the empirical maximizer
is `sstar`. -/
theorem chosen_split_eq_of_small_deviation (cand : Finset splitT)
    (sc pm : splitT → ℝ) (gamma : ℝ) (sstar chosen : splitT)
    (hstar : sstar ∈ cand) (hchosen : chosen ∈ cand)
    (hmax : ∀ s ∈ cand, sc s ≤ sc chosen)
    (hmargin : ∀ s ∈ cand, s ≠ sstar → pm s + gamma ≤ pm (sstar))
    (hdev : ∀ s ∈ cand, |sc s - pm s| < gamma / 2) : chosen = sstar := by
  by_contra hne
  have h1 := abs_lt.mp (hdev chosen hchosen)
  have h2 := abs_lt.mp (hdev sstar hstar)
  have h3 := hmargin chosen hchosen hne
  have h4 := hmax sstar hstar
  linarith [h1.2, h2.1]

variable {resp : Type*} [DecidableEq resp] {n : ℕ}

omit [DecidableEq resp] in
/-- **(C)  Every split above the cutoff is unchanged under an arbitrary
replacement of one bounded response**, off the margin-failure event.

Both the original response vector `y` and the vector `Function.update y i a`
obtained by replacing the `i`-th response by an arbitrary value `a` are assumed
to lie off the margin-failure event (all inspected scores within `γ/2` of their
conditional expectations).  Then at every node above the cutoff the two runs of
CART select the same split — namely the population maximizer. -/
theorem splits_stable_off_marginFailure
    (nodes : Finset nodeIdx) (cand : nodeIdx → Finset splitT)
    (score : nodeIdx → splitT → (Fin n → resp) → ℝ) (pm : nodeIdx → splitT → ℝ)
    (sstar : nodeIdx → splitT) (chosen : (Fin n → resp) → nodeIdx → splitT)
    (gamma : ℝ)
    (hstar : ∀ v ∈ nodes, sstar v ∈ cand v)
    (hchosen : ∀ y v, chosen y v ∈ cand v)
    (hmax : ∀ y, ∀ v ∈ nodes, ∀ s ∈ cand v, score v s y ≤ score v (chosen y v) y)
    (hmargin : ∀ v ∈ nodes, ∀ s ∈ cand v, s ≠ sstar v → pm v s + gamma ≤ pm v (sstar v))
    (y : Fin n → resp) (i : Fin n) (a : resp)
    (hdev : ∀ v ∈ nodes, ∀ s ∈ cand v, |score v s y - pm v s| < gamma / 2)
    (hdev' : ∀ v ∈ nodes, ∀ s ∈ cand v,
      |score v s (Function.update y i a) - pm v s| < gamma / 2) :
    ∀ v ∈ nodes, chosen y v = chosen (Function.update y i a) v := by
  intro v hv
  have h1 : chosen y v = sstar v :=
    chosen_split_eq_of_small_deviation (cand v) (fun s => score v s y) (pm v) gamma
      (sstar v) (chosen y v) (hstar v hv) (hchosen y v) (hmax y v hv)
      (hmargin v hv) (hdev v hv)
  have h2 : chosen (Function.update y i a) v = sstar v :=
    chosen_split_eq_of_small_deviation (cand v)
      (fun s => score v s (Function.update y i a)) (pm v) gamma
      (sstar v) (chosen (Function.update y i a) v) (hstar v hv)
      (hchosen (Function.update y i a) v) (hmax (Function.update y i a) v hv)
      (hmargin v hv) (hdev' v hv)
  rw [h1, h2]

end ArgmaxStability

/-! ## 5.  Oscillation of the conditional connection functional -/

section PsiOscillation

variable {base resp : Type*} [Fintype resp] [DecidableEq resp] {n : ℕ}

/-- Replacing the two conditioned responses `Y_i, Y_j` by `yi, yj`. -/
def pairUpdate (i j : Fin n) (yi yj : resp) (y : Fin n → resp) : Fin n → resp :=
  Function.update (Function.update y i yi) j yj

omit [Fintype resp] [DecidableEq resp] in
@[simp] lemma pairUpdate_left {i j : Fin n} (hij : i ≠ j) (yi yj : resp) (y : Fin n → resp) :
    pairUpdate i j yi yj y i = yi := by
  simp [pairUpdate, hij]

omit [Fintype resp] [DecidableEq resp] in
@[simp] lemma pairUpdate_right (i j : Fin n) (yi yj : resp) (y : Fin n → resp) :
    pairUpdate i j yi yj y j = yj := by
  simp [pairUpdate]

omit [Fintype resp] [DecidableEq resp] in
lemma pairUpdate_other {i j k : Fin n} (hk1 : k ≠ i) (hk2 : k ≠ j) (yi yj : resp)
    (y : Fin n → resp) : pairUpdate i j yi yj y k = y k := by
  simp [pairUpdate, hk1, hk2]

lemma pairUpdate_mem_fixedPair {i j : Fin n} (hij : i ≠ j) (yi yj : resp) (y : Fin n → resp) :
    pairUpdate i j yi yj y ∈ fixedPair i j yi yj := by
  rw [mem_fixedPair]
  exact ⟨pairUpdate_left hij yi yj y, pairUpdate_right i j yi yj y⟩

lemma pairUpdate_involutive {i j : Fin n} (hij : i ≠ j) (yi yj yi' yj' : resp)
    {y : Fin n → resp} (hy : y ∈ fixedPair i j yi yj) :
    pairUpdate i j yi yj (pairUpdate i j yi' yj' y) = y := by
  rw [mem_fixedPair] at hy
  funext k
  by_cases hk1 : k = i
  · subst hk1; rw [pairUpdate_left hij, hy.1]
  · by_cases hk2 : k = j
    · subst hk2; rw [pairUpdate_right, hy.2]
    · rw [pairUpdate_other hk1 hk2, pairUpdate_other hk1 hk2]

omit [Fintype resp] [DecidableEq resp] in
lemma restWeight_pairUpdate (w : base → Fin n → resp → ℝ) (b : base) (i j : Fin n)
    (yi yj : resp) (y : Fin n → resp) :
    restWeight w b i j (pairUpdate i j yi yj y) = restWeight w b i j y := by
  rw [restWeight, restWeight]
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  rw [pairUpdate_other hk.2 hk.1]

/-- Reindexing a pinned-fibre sum by the two-coordinate replacement. -/
lemma sum_fixedPair_reindex (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (yi yj yi' yj' : resp) (F : (Fin n → resp) → ℝ) :
    ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * F (pairUpdate i j yi' yj' y)
      = ∑ z ∈ fixedPair i j yi' yj', restWeight w b i j z * F z := by
  refine Finset.sum_nbij' (pairUpdate i j yi' yj') (pairUpdate i j yi yj)
    (fun y _ => pairUpdate_mem_fixedPair hij yi' yj' y)
    (fun z _ => pairUpdate_mem_fixedPair hij yi yj z)
    (fun y hy => pairUpdate_involutive hij yi yj yi' yj' hy)
    (fun z hz => pairUpdate_involutive hij yi' yj' yi yj hz)
    (fun y _ => ?_)
  rw [restWeight_pairUpdate]

private lemma abs_prod_sub_prod_le (a b a' b' : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb' : b' ∈ Set.Icc (0:ℝ) 1) :
    |a * b - a' * b'| ≤ |b - b'| + |a - a'| := by
  have hrw : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [hrw]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a| ≤ 1 := by
    rw [abs_of_nonneg ha.1]; exact ha.2
  have h2 : |b'| ≤ 1 := by
    rw [abs_of_nonneg hb'.1]; exact hb'.2
  have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b - b'))
  have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (a - a'))
  linarith

/-- **(D)  The two-replacement connection bound.**

At a fixed base state `b` (covariates, both randomizations) and for an ordered
pair `i ≠ j`, let `bad` be the exceptional event (margin failure *or* bad cutoff
geometry), whose conditional probability under *every* pinning of `(Y_i,Y_j)` is
at most `rho`, and suppose that off `bad` a simultaneous replacement of the two
responses `Y_i, Y_j` moves each of the two query-averaged connection
coordinates by a total of at most `2 m` (this is the cutoff-locality input: the
affected region is contained in the union of the two cutoff cells and has mass
at most `m` in each coordinate).  Then

  `|ψ_{i,j}(a,b) - ψ_{i,j}(a',b')| ≤ 2 rho + 2 m`

for arbitrary pinnings, and hence `|ψ_{i,j}(a,b) - ψ_{i,j}| ≤ 2 rho + 2 m`
(`abs_psiCond_sub_psiMean_le_of_pair_locality`).  With `rho = β + δ` this is the
requested `2 (β + δ + m)`.

The endpoint `X_i` is **not** assumed to lie in both cutoff cells: the locality
input is supplied by the arbitrary-endpoint theorem
`expected_connection_change_le_regionMass`. -/
theorem psiCond_osc_le_of_pair_locality (w : base → Fin n → resp → ℝ) (b : base)
    {i j : Fin n} (hij : i ≠ j)
    (hw : ∀ k, ∑ r, w b k r = 1) (hwnn : ∀ k r, 0 ≤ w b k r)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ)
    (hZ : ∀ y, Z b y i ∈ Set.Icc (0:ℝ) 1) (hZ' : ∀ y, Z' b y j ∈ Set.Icc (0:ℝ) 1)
    (bad : (Fin n → resp) → Prop) (rho m : ℝ) (hm : 0 ≤ m)
    (hbadprob : ∀ yi yj : resp,
      ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (if bad y then (1:ℝ) else 0) ≤ rho)
    (hgood : ∀ y y' : Fin n → resp, ¬ bad y → ¬ bad y' →
      (∀ k, k ≠ i → k ≠ j → y k = y' k) →
      |Z b y i - Z b y' i| + |Z' b y j - Z' b y' j| ≤ 2 * m)
    (yi yj yi' yj' : resp) :
    |psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j yi' yj'| ≤ 2 * rho + 2 * m := by
  classical
  set P : (Fin n → resp) → ℝ := fun y => Z b y i * Z' b y j with hP
  set sigma : (Fin n → resp) → (Fin n → resp) := pairUpdate i j yi' yj' with hsigma
  have hsecond : psiCond w Z Z' b i j yi' yj'
      = ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * P (sigma y) := by
    rw [psiCond]
    exact (sum_fixedPair_reindex w b hij yi yj yi' yj' P).symm
  have hdiff : psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j yi' yj'
      = ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (P y - P (sigma y)) := by
    rw [psiCond, hsecond, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hptwise : ∀ y : Fin n → resp,
      |P y - P (sigma y)|
        ≤ (if bad y then (1:ℝ) else 0) + (if bad (sigma y) then (1:ℝ) else 0) + 2 * m := by
    intro y
    have hbase : |P y - P (sigma y)| ≤ |Z' b y j - Z' b (sigma y) j| + |Z b y i - Z b (sigma y) i| :=
      abs_prod_sub_prod_le _ _ _ _ (hZ y) (hZ' (sigma y))
    by_cases hb1 : bad y
    · have h01 : |P y - P (sigma y)| ≤ 1 := by
        have h1 := hZ y; have h2 := hZ' y; have h3 := hZ (sigma y); have h4 := hZ' (sigma y)
        have hA : (0:ℝ) ≤ P y := mul_nonneg h1.1 h2.1
        have hB : P y ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
        have hC : (0:ℝ) ≤ P (sigma y) := mul_nonneg h3.1 h4.1
        have hD : P (sigma y) ≤ 1 := by nlinarith [h3.1, h3.2, h4.1, h4.2]
        rw [abs_le]; constructor <;> linarith
      have : (0:ℝ) ≤ (if bad (sigma y) then (1:ℝ) else 0) := by split <;> norm_num
      rw [if_pos hb1]; linarith
    · by_cases hb2 : bad (sigma y)
      · have h01 : |P y - P (sigma y)| ≤ 1 := by
          have h1 := hZ y; have h2 := hZ' y; have h3 := hZ (sigma y); have h4 := hZ' (sigma y)
          have hA : (0:ℝ) ≤ P y := mul_nonneg h1.1 h2.1
          have hB : P y ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
          have hC : (0:ℝ) ≤ P (sigma y) := mul_nonneg h3.1 h4.1
          have hD : P (sigma y) ≤ 1 := by nlinarith [h3.1, h3.2, h4.1, h4.2]
          rw [abs_le]; constructor <;> linarith
        have : (0:ℝ) ≤ (if bad y then (1:ℝ) else 0) := by split <;> norm_num
        rw [if_pos hb2]; linarith
      · have hagree : ∀ k, k ≠ i → k ≠ j → y k = sigma y k := fun k hk1 hk2 =>
          (pairUpdate_other hk1 hk2 yi' yj' y).symm
        have hg := hgood y (sigma y) hb1 hb2 hagree
        rw [if_neg hb1, if_neg hb2]
        linarith
  rw [hdiff]
  calc |∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (P y - P (sigma y))|
      ≤ ∑ y ∈ fixedPair i j yi yj, |restWeight w b i j y * (P y - P (sigma y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y *
          ((if bad y then (1:ℝ) else 0) + (if bad (sigma y) then (1:ℝ) else 0) + 2 * m) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hrw : 0 ≤ restWeight w b i j y :=
          Finset.prod_nonneg fun k _ => hwnn k (y k)
        rw [abs_mul, abs_of_nonneg hrw]
        exact mul_le_mul_of_nonneg_left (hptwise y) hrw
    _ = (∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (if bad y then (1:ℝ) else 0))
        + (∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (if bad (sigma y) then (1:ℝ) else 0))
        + (∑ y ∈ fixedPair i j yi yj, restWeight w b i j y) * (2 * m) := by
        have hsplit : ∀ y : Fin n → resp, restWeight w b i j y *
            (((if bad y then (1:ℝ) else 0) + if bad (sigma y) then (1:ℝ) else 0) + 2 * m)
            = restWeight w b i j y * (if bad y then (1:ℝ) else 0)
              + restWeight w b i j y * (if bad (sigma y) then (1:ℝ) else 0)
              + restWeight w b i j y * (2 * m) := fun y => by ring
        rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ rho + rho + 1 * (2 * m) := by
        have h1 := hbadprob yi yj
        have h2 : (∑ y ∈ fixedPair i j yi yj,
            restWeight w b i j y * (if bad (sigma y) then (1:ℝ) else 0)) ≤ rho := by
          rw [sum_fixedPair_reindex w b hij yi yj yi' yj' (fun z => if bad z then (1:ℝ) else 0)]
          exact hbadprob yi' yj'
        rw [sum_restWeight w b hij hw yi yj]
        linarith
    _ = 2 * rho + 2 * m := by ring

/-- The centered form of **(D)**: every conditional value of `ψ_{i,j}` is within
`2 rho + 2 m` of `ψ_{i,j}`, because `ψ_{i,j}` is a convex average of those
values. -/
theorem abs_psiCond_sub_psiMean_le_of_pair_locality (w : base → Fin n → resp → ℝ) (b : base)
    {i j : Fin n} (hij : i ≠ j)
    (hw : ∀ k, ∑ r, w b k r = 1) (hwnn : ∀ k r, 0 ≤ w b k r)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ)
    (hZ : ∀ y, Z b y i ∈ Set.Icc (0:ℝ) 1) (hZ' : ∀ y, Z' b y j ∈ Set.Icc (0:ℝ) 1)
    (bad : (Fin n → resp) → Prop) (rho m : ℝ) (hm : 0 ≤ m)
    (hbadprob : ∀ yi yj : resp,
      ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (if bad y then (1:ℝ) else 0) ≤ rho)
    (hgood : ∀ y y' : Fin n → resp, ¬ bad y → ¬ bad y' →
      (∀ k, k ≠ i → k ≠ j → y k = y' k) →
      |Z b y i - Z b y' i| + |Z' b y j - Z' b y' j| ≤ 2 * m)
    (yi yj : resp) :
    |psiCond w Z Z' b i j yi yj - psiMean w Z Z' b i j| ≤ 2 * rho + 2 * m :=
  abs_psiCond_sub_psiMean_le w Z Z' b hw hwnn (2 * rho + 2 * m)
    (fun a c a' c' => psiCond_osc_le_of_pair_locality w b hij hw hwnn Z Z' hZ hZ' bad rho m hm
      hbadprob hgood a c a' c') yi yj

end PsiOscillation

/-! ## 6.  The exact SBV H2.1 quantity `(E M)²` -/

section ExactQuantity

variable {base resp : Type*} [Fintype resp] [DecidableEq resp] [Fintype base] {n : ℕ}

/-- **The exact SBV H2.1 quantity**

  `H_SBV = (E M)²`,  `M = max_{i ≠ j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|`.

The maximum `h2Max` is taken pointwise in the base state `b` (covariates and
both randomizations) and in the *single common* response vector `y`; it is then
averaged over the conditional response law `fullWeight` and over the base law
`pb`; the square is applied **outside** both expectations.  This is exactly the
SBV quantity, not the `L²` envelope `E[M²]` (which is `h2Exact` of
`BRTC.CART.SBVFiniteH2Quantity`). -/
noncomputable def exactSbvH2 (pb : base → ℝ) (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (hne : (pairSet n).Nonempty) : ℝ :=
  (∑ b, pb b * ∑ y, fullWeight w b y * h2Max w Z Z' b y hne) ^ 2

/-- The envelope for the exact quantity: a uniform bound `D` on the centered
conditional connection functional gives `H_SBV ≤ D²`. -/
theorem exactSbvH2_le_of_centered (pb : base → ℝ) (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (hne : (pairSet n).Nonempty)
    (hpb : ∀ b, 0 ≤ pb b) (hpbsum : ∑ b, pb b = 1)
    (hw : ∀ b k, ∑ r, w b k r = 1) (hwnn : ∀ b k r, 0 ≤ w b k r)
    (D : ℝ)
    (hcent : ∀ b, ∀ p ∈ pairSet n, ∀ yi yj : resp,
      |psiCond w Z Z' b p.1 p.2 yi yj - psiMean w Z Z' b p.1 p.2| ≤ D) :
    exactSbvH2 pb w Z Z' hne ≤ D ^ 2 := by
  have hinner : ∀ b, (∑ y, fullWeight w b y * h2Max w Z Z' b y hne) ≤ D := by
    intro b
    have hmax : ∀ y : Fin n → resp, h2Max w Z Z' b y hne ≤ D := by
      intro y
      rw [h2Max]
      exact Finset.sup'_le _ _ fun p hp => hcent b p hp (y p.1) (y p.2)
    calc ∑ y, fullWeight w b y * h2Max w Z Z' b y hne ≤ ∑ y, fullWeight w b y * D := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (hmax y)
            (Finset.prod_nonneg fun k _ => hwnn b k (y k))
      _ = D := by rw [← Finset.sum_mul, sum_fullWeight w b (hw b), one_mul]
  have hinner0 : ∀ b, 0 ≤ ∑ y, fullWeight w b y * h2Max w Z Z' b y hne := by
    intro b
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (h2Max_nonneg w Z Z' b y hne)
    exact Finset.prod_nonneg fun k _ => hwnn b k (y k)
  have hup : (∑ b, pb b * ∑ y, fullWeight w b y * h2Max w Z Z' b y hne) ≤ D := by
    calc ∑ b, pb b * ∑ y, fullWeight w b y * h2Max w Z Z' b y hne
        ≤ ∑ b, pb b * D :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hinner b) (hpb b)
      _ = D := by rw [← Finset.sum_mul, hpbsum, one_mul]
  have hlow : 0 ≤ ∑ b, pb b * ∑ y, fullWeight w b y * h2Max w Z Z' b y hne :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hpb b) (hinner0 b)
  rw [exactSbvH2]
  exact pow_le_pow_left₀ hlow hup 2

end ExactQuantity

/-! ## 7.  The query-averaged connection coordinates -/

section ConnectionCoordinates

variable {X leafLabel base resp : Type*} [Fintype X] {n : ℕ}

/-- The connection coordinate `Z_i = ∫ 1{leaf(x) = leaf(X_i)} dμ_X(x)`: the
probability that an independent query is connected to the `i`-th training point.
The query is averaged *inside* the coordinate, which is what makes the pairwise
maximum of the H2 quantity meaningful. -/
noncomputable def connCoord (muX : X → ℝ) (leaf : base → (Fin n → resp) → X → leafLabel)
    (xpt : base → Fin n → X) : base → (Fin n → resp) → Fin n → ℝ :=
  fun b y i => ∑ x, muX x * connInd (leaf b y) x (xpt b i)

lemma connCoord_mem_Icc (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x) (hmusum : ∑ x, muX x = 1)
    (leaf : base → (Fin n → resp) → X → leafLabel) (xpt : base → Fin n → X)
    (b : base) (y : Fin n → resp) (i : Fin n) :
    connCoord muX leaf xpt b y i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · refine Finset.sum_nonneg fun x _ => mul_nonneg (hmu x) ?_
    rw [connInd]; split <;> norm_num
  · calc ∑ x, muX x * connInd (leaf b y) x (xpt b i) ≤ ∑ x, muX x * 1 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hmu x)
          rw [connInd]; split <;> norm_num
      _ = 1 := by rw [Finset.sum_congr rfl (fun x _ => mul_one (muX x)), hmusum]

/-- The connection coordinate moves by at most the mass of the affected region.
This is the arbitrary-endpoint locality theorem in coordinate form. -/
lemma abs_connCoord_sub_le (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x)
    (leaf : base → (Fin n → resp) → X → leafLabel) (xpt : base → Fin n → X)
    (b : base) (y y' : Fin n → resp) (i : Fin n) (S : X → Prop)
    (hout : ∀ x, ¬ S x → leaf b y x = leaf b y' x)
    (hsep : LeafSubset (leaf b y) S) (hsep' : LeafSubset (leaf b y') S)
    (m : ℝ) (hmass : cellMass muX S ≤ m) :
    |connCoord muX leaf xpt b y i - connCoord muX leaf xpt b y' i| ≤ m := by
  have hdiff : connCoord muX leaf xpt b y i - connCoord muX leaf xpt b y' i
      = ∑ x, muX x * (connInd (leaf b y) x (xpt b i) - connInd (leaf b y') x (xpt b i)) := by
    rw [connCoord, connCoord, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hdiff]
  calc |∑ x, muX x * (connInd (leaf b y) x (xpt b i) - connInd (leaf b y') x (xpt b i))|
      ≤ ∑ x, |muX x * (connInd (leaf b y) x (xpt b i) - connInd (leaf b y') x (xpt b i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, muX x * |connInd (leaf b y) x (xpt b i) - connInd (leaf b y') x (xpt b i)| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hmu x)]
    _ ≤ cellMass muX S :=
        expected_connection_change_le_regionMass muX hmu (leaf b y) (leaf b y') S hout hsep hsep'
          (xpt b i)
    _ ≤ m := hmass

end ConnectionCoordinates

/-! ## 8.  Pinning two responses moves a conditional expected score by `≤ 2c` -/

section PinnedMean

variable {base resp : Type*} [Fintype resp] [DecidableEq resp] {n : ℕ}

/-- Pinning the two conditioned responses moves the expectation of a function
with one-coordinate wobble `c` by at most `2 c`. -/
theorem abs_pinnedMean_sub_mean_le (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (hw : ∀ k, ∑ r, w b k r = 1) (hwnn : ∀ k r, 0 ≤ w b k r)
    (f : (Fin n → resp) → ℝ) (c : ℝ)
    (hbd : ∀ (kk : Fin n) (y : Fin n → resp) (r : resp),
      |f y - f (Function.update y kk r)| ≤ c)
    (yi yj : resp) :
    |pexp (pinLaw w b i j yi yj) f - respExp w b f| ≤ 2 * c := by
  classical
  set Zf : base → (Fin n → resp) → Fin n → ℝ := fun _ y _ => f y with hZf
  set Z1 : base → (Fin n → resp) → Fin n → ℝ := fun _ _ _ => (1:ℝ) with hZ1
  have hpsiCond : ∀ a c' : resp,
      psiCond w Zf Z1 b i j a c' = pexp (pinLaw w b i j a c') f := by
    intro a c'
    rw [psiCond, ← sum_fixedPair_eq_pexp w b hij a c' f]
    exact Finset.sum_congr rfl fun y _ => by simp [hZf, hZ1]
  have hpsiMean : psiMean w Zf Z1 b i j = respExp w b f := by
    rw [psiMean_eq_respExp w Zf Z1 b hij]
    exact Finset.sum_congr rfl fun y _ => by simp [hZf, hZ1]
  -- oscillation of the pinned expectation in the pinning
  have hosc : ∀ a c' a' c'' : resp,
      |psiCond w Zf Z1 b i j a c' - psiCond w Zf Z1 b i j a' c''| ≤ 2 * c := by
    intro a c' a' c''
    have hsecond : psiCond w Zf Z1 b i j a' c''
        = ∑ y ∈ fixedPair i j a c', restWeight w b i j y * f (pairUpdate i j a' c'' y) := by
      rw [psiCond]
      have hcongr : ∑ y ∈ fixedPair i j a' c'', restWeight w b i j y * (Zf b y i * Z1 b y j)
          = ∑ y ∈ fixedPair i j a' c'', restWeight w b i j y * f y :=
        Finset.sum_congr rfl fun y _ => by simp [hZf, hZ1]
      rw [hcongr, ← sum_fixedPair_reindex w b hij a c' a' c'' f]
    have hfirst : psiCond w Zf Z1 b i j a c'
        = ∑ y ∈ fixedPair i j a c', restWeight w b i j y * f y := by
      rw [psiCond]
      exact Finset.sum_congr rfl fun y _ => by simp [hZf, hZ1]
    have hstep : ∀ y : Fin n → resp, |f y - f (pairUpdate i j a' c'' y)| ≤ 2 * c := by
      intro y
      have h1 := hbd i y a'
      have h2 := hbd j (Function.update y i a') c''
      have hchain : |f y - f (pairUpdate i j a' c'' y)|
          ≤ |f y - f (Function.update y i a')|
            + |f (Function.update y i a') - f (pairUpdate i j a' c'' y)| :=
        abs_sub_le _ _ _
      rw [pairUpdate] at hchain ⊢
      linarith
    rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
    calc |∑ y ∈ fixedPair i j a c', (restWeight w b i j y * f y
            - restWeight w b i j y * f (pairUpdate i j a' c'' y))|
        ≤ ∑ y ∈ fixedPair i j a c', |restWeight w b i j y * f y
            - restWeight w b i j y * f (pairUpdate i j a' c'' y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ fixedPair i j a c', restWeight w b i j y * (2 * c) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hrw : 0 ≤ restWeight w b i j y :=
            Finset.prod_nonneg fun kk _ => hwnn kk (y kk)
          have : restWeight w b i j y * f y - restWeight w b i j y * f (pairUpdate i j a' c'' y)
              = restWeight w b i j y * (f y - f (pairUpdate i j a' c'' y)) := by ring
          rw [this, abs_mul, abs_of_nonneg hrw]
          exact mul_le_mul_of_nonneg_left (hstep y) hrw
      _ = 2 * c := by
          rw [← Finset.sum_mul, sum_restWeight w b hij hw a c', one_mul]
  have hmain := abs_psiCond_sub_psiMean_le w Zf Z1 b hw hwnn (2 * c) hosc yi yj
  rwa [hpsiCond yi yj, hpsiMean] at hmain

/-- **The margin bridge.**  An unconditional margin `gamma0` for the expected
score yields a margin `gamma0 - 4 c` for the *pinned* conditional expected
score, where `c` is the one-response wobble.  With `c = 12 B²/k` the loss is
`48 B²/k`, so the standing hypothesis `48 B²/k < gamma0` is exactly what makes
the pinned margin positive. -/
theorem pinnedMargin_of_unconditional_margin (w : base → Fin n → resp → ℝ) (b : base)
    {i j : Fin n} (hij : i ≠ j) (hw : ∀ k, ∑ r, w b k r = 1) (hwnn : ∀ k r, 0 ≤ w b k r)
    (f g : (Fin n → resp) → ℝ) (c gamma0 : ℝ)
    (hbf : ∀ (kk : Fin n) (y : Fin n → resp) (r : resp), |f y - f (Function.update y kk r)| ≤ c)
    (hbg : ∀ (kk : Fin n) (y : Fin n → resp) (r : resp), |g y - g (Function.update y kk r)| ≤ c)
    (hmargin : respExp w b f + gamma0 ≤ respExp w b g) (yi yj : resp) :
    pexp (pinLaw w b i j yi yj) f + (gamma0 - 4 * c)
      ≤ pexp (pinLaw w b i j yi yj) g := by
  have h1 := abs_le.mp (abs_pinnedMean_sub_mean_le w b hij hw hwnn f c hbf yi yj)
  have h2 := abs_le.mp (abs_pinnedMean_sub_mean_le w b hij hw hwnn g c hbg yi yj)
  linarith [h1.2, h2.1]

end PinnedMean

/-! ## 9.  The finite-grid positive CART theorem -/

section Main

variable {X leafLabel base resp nodeIdx splitT : Type*}
  [Fintype X] [Fintype resp] [DecidableEq resp] [Fintype base]
  [DecidableEq nodeIdx] [DecidableEq splitT] {n : ℕ}

/-- **(E)  The finite-grid positive CART theorem for the exact SBV H2.1
quantity.**

Every hypothesis is explicit:

* *finiteness* — `X` (query/covariate grid), `resp` (response alphabet),
  `base` (covariates of the sample together with both CART randomizations) are
  finite types; the inspected node/split family `insp b` is a `Finset` of
  cardinality at most `L`;
* *probability* — `muX` is a probability law on the query, `pb` on the base
  state, and `w b k ·` on each response coordinate;
* *conditional independence* — the conditional response law is the product
  `fullWeight`, i.e. the responses are independent given the base state;
* *boundedness* — responses enter only through the verified score wobble
  `cdiff` and the variance proxy `144 B⁴/k` (the value produced by
  `|Y_i| ≤ B` and the `12 B²/N` one-response wobble at a node of size `N ≥ k`,
  see `nodeVarianceProxy_le`);
* *optimality* — at every inspected node CART maximizes its empirical score over
  the covariate-measurable candidate family `cand b v` (`hchosen_max`);
* *margin* — the conditional expected score (given the covariates, both
  randomizations and the two conditioned responses of the SBV construction) has
  the unique maximizer `sstar b v`, separated by `gamma`;
* *positive conditional margin* — `gamma > 0`.  When the margin is known only
  before pinning `(Y_i,Y_j)`, `pinnedMargin_of_unconditional_margin` supplies
  the separate conversion `gamma = gamma0 - 48 B²/k`; positivity then requires
  `48 B²/k < gamma0`;
* *cutoff geometry* — outside an event of conditional probability at most
  `delta` the cutoff cells are good (the positivity hypothesis `0 ≤ delta` is
  stated explicitly as requested, although the proof does not need it), and
* *cutoff locality* — when the two runs agree on every split above the cutoff
  and the geometry is good, the two trees differ only inside a region of
  population mass at most `m` (the union of the cutoff cells of `X_i` and
  `X_j`; if each single cutoff cell has mass at most `m₀`, take `m = 2 m₀`, see
  `pairMass_le_two_cellMass`).  Below the cutoff the trees are arbitrary and
  response-dependent, and the training endpoint is *not* assumed to lie in the
  affected region.

The conclusion is the exact SBV quantity `H_SBV = (E M)²`, with the maximum
inside the expectation, one common response vector, and the square outside:

  `H_SBV ≤ 4 (β + δ + m)²`,  `β = 2 L exp(-k γ²/(1152 B⁴))`.

This is the response-stability (H2) channel only; cell shrinkage and coverage
are separate requirements. -/
theorem finiteGridCART_exact_sbvH2_bound
    (muX : X → ℝ) (hmu : ∀ x, 0 ≤ muX x) (hmusum : ∑ x, muX x = 1)
    (pb : base → ℝ) (hpb : ∀ b, 0 ≤ pb b) (hpbsum : ∑ b, pb b = 1)
    (w : base → Fin n → resp → ℝ) (hwnn : ∀ b k r, 0 ≤ w b k r) (hw : ∀ b k, ∑ r, w b k r = 1)
    (xpt : base → Fin n → X)
    (leaf leaf' : base → (Fin n → resp) → X → leafLabel)
    (nodes : base → Finset nodeIdx) (cand : base → nodeIdx → Finset splitT)
    (insp : base → Finset (nodeIdx × splitT))
    (hinsp : ∀ b, ∀ v ∈ nodes b, ∀ s ∈ cand b v, (v, s) ∈ insp b)
    (L : ℝ) (hLnn : 0 ≤ L) (hcard : ∀ b, ((insp b).card : ℝ) ≤ L)
    (score : base → nodeIdx → splitT → (Fin n → resp) → ℝ)
    (chosen : base → (Fin n → resp) → nodeIdx → splitT)
    (hchosen_mem : ∀ b y v, chosen b y v ∈ cand b v)
    (hchosen_max : ∀ b y, ∀ v ∈ nodes b, ∀ s ∈ cand b v,
      score b v s y ≤ score b v (chosen b y v) y)
    (cdiff : base → nodeIdx × splitT → Fin n → ℝ) (hc0 : ∀ b vs i, 0 ≤ cdiff b vs i)
    (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (hbd : ∀ b, ∀ vs ∈ insp b, ∀ (i : Fin n) (y : Fin n → resp) (r : resp),
      |score b vs.1 vs.2 y - score b vs.1 vs.2 (Function.update y i r)| ≤ cdiff b vs i)
    (hvar : ∀ b, ∀ vs ∈ insp b, ∑ i, (cdiff b vs i)^2 ≤ 144 * B^4 / k)
    (sstar : base → nodeIdx → splitT) (gamma : ℝ) (hgamma : 0 < gamma)
    (hstar_mem : ∀ b, ∀ v ∈ nodes b, sstar b v ∈ cand b v)
    (hmargin : ∀ (b : base) (i j : Fin n), i ≠ j → ∀ yi yj : resp, ∀ v ∈ nodes b,
      ∀ s ∈ cand b v, s ≠ sstar b v →
      pexp (pinLaw w b i j yi yj) (score b v s) + gamma
        ≤ pexp (pinLaw w b i j yi yj) (score b v (sstar b v)))
    (geomBad : base → (Fin n → resp) → Prop) (delta : ℝ) (hdelta : 0 ≤ delta)
    (hgeom : ∀ (b : base) (i j : Fin n), i ≠ j → ∀ yi yj : resp,
      ∑ y ∈ fixedPair i j yi yj,
          restWeight w b i j y * (if geomBad b y then (1:ℝ) else 0) ≤ delta)
    (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ (b : base) (i j : Fin n) (y y' : Fin n → resp),
      (∀ kk, kk ≠ i → kk ≠ j → y kk = y' kk) →
      (∀ v ∈ nodes b, chosen b y v = chosen b y' v) → ¬ geomBad b y → ¬ geomBad b y' →
      ∃ S : X → Prop, (∀ x, ¬ S x → leaf b y x = leaf b y' x) ∧
        LeafSubset (leaf b y) S ∧ LeafSubset (leaf b y') S ∧ cellMass muX S ≤ m)
    (hlocal' : ∀ (b : base) (i j : Fin n) (y y' : Fin n → resp),
      (∀ kk, kk ≠ i → kk ≠ j → y kk = y' kk) →
      (∀ v ∈ nodes b, chosen b y v = chosen b y' v) → ¬ geomBad b y → ¬ geomBad b y' →
      ∃ S : X → Prop, (∀ x, ¬ S x → leaf' b y x = leaf' b y' x) ∧
        LeafSubset (leaf' b y) S ∧ LeafSubset (leaf' b y') S ∧ cellMass muX S ≤ m)
    (hne : (pairSet n).Nonempty) :
    exactSbvH2 pb w (connCoord muX leaf xpt) (connCoord muX leaf' xpt) hne
      ≤ 4 * (2 * L * Real.exp (-(k * gamma^2) / (1152 * B^4)) + delta + m)^2 := by
  classical
  set beta := 2 * L * Real.exp (-(k * gamma^2) / (1152 * B^4)) with hbetadef
  have hbeta0 : 0 ≤ beta := by
    rw [hbetadef]; positivity
  have hgamma0 : 0 ≤ gamma := hgamma.le
  have hcent : ∀ b : base, ∀ p ∈ pairSet n, ∀ yi yj : resp,
      |psiCond w (connCoord muX leaf xpt) (connCoord muX leaf' xpt) b p.1 p.2 yi yj
        - psiMean w (connCoord muX leaf xpt) (connCoord muX leaf' xpt) b p.1 p.2|
        ≤ 2 * (beta + delta) + 2 * m := by
    intro b p hp yi yj
    rw [mem_pairSet] at hp
    set i := p.1
    set j := p.2
    -- the exceptional event: margin failure at the configuration's own pinning,
    -- or bad cutoff geometry
    obtain ⟨bad, hbaddef⟩ : ∃ bad : (Fin n → resp) → Prop, bad = fun y =>
      (∃ vs ∈ insp b, gamma/2 ≤
        |score b vs.1 vs.2 y - pexp (pinLaw w b i j (y i) (y j)) (score b vs.1 vs.2)|)
      ∨ geomBad b y := ⟨_, rfl⟩
    -- (a) the conditional probability of the exceptional event
    have hbadprob : ∀ a c : resp,
        ∑ y ∈ fixedPair i j a c, restWeight w b i j y * (if bad y then (1:ℝ) else 0)
          ≤ beta + delta := by
      intro a c
      set Q : (Fin n → resp) → Prop := fun y => ∃ vs ∈ insp b, gamma/2 ≤
        |score b vs.1 vs.2 y - pexp (pinLaw w b i j a c) (score b vs.1 vs.2)| with hQdef
      have hpt : ∀ y ∈ fixedPair i j a c,
          restWeight w b i j y * (if bad y then (1:ℝ) else 0)
            ≤ restWeight w b i j y * (if Q y then (1:ℝ) else 0)
              + restWeight w b i j y * (if geomBad b y then (1:ℝ) else 0) := by
        intro y hy
        rw [mem_fixedPair] at hy
        have hrw : 0 ≤ restWeight w b i j y :=
          Finset.prod_nonneg fun kk _ => hwnn b kk (y kk)
        have hpin : (y i) = a := hy.1
        have hpin2 : (y j) = c := hy.2
        have hiff : bad y ↔ (Q y ∨ geomBad b y) := by
          simp only [hbaddef, hQdef, hpin, hpin2]
        have hn1 : 0 ≤ restWeight w b i j y * (if Q y then (1:ℝ) else 0) :=
          mul_nonneg hrw (by split <;> norm_num)
        have hn2 : 0 ≤ restWeight w b i j y * (if geomBad b y then (1:ℝ) else 0) :=
          mul_nonneg hrw (by split <;> norm_num)
        by_cases hb : bad y
        · rw [if_pos hb, mul_one]
          rcases hiff.mp hb with hq | hg
          · rw [if_pos hq, mul_one] at hn1 ⊢; linarith
          · rw [if_pos hg, mul_one] at hn2 ⊢; linarith
        · rw [if_neg hb, mul_zero]; linarith
      have hsplit : ∑ y ∈ fixedPair i j a c, restWeight w b i j y * (if bad y then (1:ℝ) else 0)
          ≤ (∑ y ∈ fixedPair i j a c, restWeight w b i j y * (if Q y then (1:ℝ) else 0))
            + ∑ y ∈ fixedPair i j a c,
                restWeight w b i j y * (if geomBad b y then (1:ℝ) else 0) := by
        calc ∑ y ∈ fixedPair i j a c, restWeight w b i j y * (if bad y then (1:ℝ) else 0)
            ≤ ∑ y ∈ fixedPair i j a c, (restWeight w b i j y * (if Q y then (1:ℝ) else 0)
                + restWeight w b i j y * (if geomBad b y then (1:ℝ) else 0)) :=
              Finset.sum_le_sum hpt
          _ = _ := Finset.sum_add_distrib
      have hmarg : (∑ y ∈ fixedPair i j a c, restWeight w b i j y * (if Q y then (1:ℝ) else 0))
          ≤ beta := by
        rw [sum_fixedPair_eq_pexp w b hp a c (fun y => if Q y then (1:ℝ) else 0), pexp]
        have hconv : ∑ y, prodWeight (pinLaw w b i j a c) y * (if Q y then (1:ℝ) else 0)
            = ∑ y ∈ univ.filter (fun y => Q y), prodWeight (pinLaw w b i j a c) y := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun y _ => by split <;> simp
        rw [hconv, hbetadef]
        exact finiteGridCART_marginFailure_prob_le (pinLaw w b i j a c)
          (pinLaw_nonneg w b i j a c (hwnn b)) (pinLaw_sum w b i j a c (hw b))
          (insp b) L (hcard b) (fun vs y => score b vs.1 vs.2 y) (cdiff b) (hc0 b)
          (hbd b) B k gamma hB hk hgamma0 (hvar b)
      have hgeo := hgeom b i j hp a c
      linarith
    -- (b) off the exceptional event the two connection coordinates barely move
    have hgood : ∀ y y' : Fin n → resp, ¬ bad y → ¬ bad y' →
        (∀ kk, kk ≠ i → kk ≠ j → y kk = y' kk) →
        |connCoord muX leaf xpt b y i - connCoord muX leaf xpt b y' i|
          + |connCoord muX leaf' xpt b y j - connCoord muX leaf' xpt b y' j| ≤ 2 * m := by
      intro y y' hby hby' hagree
      have hdev : ∀ (z : Fin n → resp), ¬ bad z → ∀ v ∈ nodes b, ∀ s ∈ cand b v,
          |score b v s z - pexp (pinLaw w b i j (z i) (z j)) (score b v s)| < gamma / 2 := by
        intro z hbz v hv s hs
        by_contra hcon
        push_neg at hcon
        exact hbz (by simp only [hbaddef]; exact Or.inl ⟨(v, s), hinsp b v hv s hs, hcon⟩)
      have hsel : ∀ (z : Fin n → resp), ¬ bad z → ∀ v ∈ nodes b, chosen b z v = sstar b v := by
        intro z hbz v hv
        exact chosen_split_eq_of_small_deviation (cand b v) (fun s => score b v s z)
          (fun s => pexp (pinLaw w b i j (z i) (z j)) (score b v s)) gamma
          (sstar b v) (chosen b z v) (hstar_mem b v hv) (hchosen_mem b z v)
          (fun s hs => hchosen_max b z v hv s hs)
          (fun s hs hsne => hmargin b i j hp (z i) (z j) v hv s hs hsne)
          (fun s hs => hdev z hbz v hv s hs)
      have hsame : ∀ v ∈ nodes b, chosen b y v = chosen b y' v := by
        intro v hv
        rw [hsel y hby v hv, hsel y' hby' v hv]
      have hg1 : ¬ geomBad b y := fun hg => hby (by simp only [hbaddef]; exact Or.inr hg)
      have hg2 : ¬ geomBad b y' := fun hg => hby' (by simp only [hbaddef]; exact Or.inr hg)
      obtain ⟨S, hout, hsep, hsep', hmass⟩ := hlocal b i j y y' hagree hsame hg1 hg2
      obtain ⟨S2, hout2, hsep2, hsep2', hmass2⟩ := hlocal' b i j y y' hagree hsame hg1 hg2
      have h1 := abs_connCoord_sub_le muX hmu leaf xpt b y y' i S hout hsep hsep' m hmass
      have h2 := abs_connCoord_sub_le muX hmu leaf' xpt b y y' j S2 hout2 hsep2 hsep2' m hmass2
      linarith
    exact abs_psiCond_sub_psiMean_le_of_pair_locality w b hp (hw b) (hwnn b)
      (connCoord muX leaf xpt) (connCoord muX leaf' xpt)
      (fun y => connCoord_mem_Icc muX hmu hmusum leaf xpt b y i)
      (fun y => connCoord_mem_Icc muX hmu hmusum leaf' xpt b y j)
      bad (beta + delta) m hm hbadprob hgood yi yj
  have hmain := exactSbvH2_le_of_centered pb w (connCoord muX leaf xpt)
    (connCoord muX leaf' xpt) hne hpb hpbsum hw hwnn (2 * (beta + delta) + 2 * m) hcent
  refine hmain.trans ?_
  rw [hbetadef]
  ring_nf
  exact le_refl _

end Main

/-! ## 10. Part (F): the asymptotic corollary

The literal statement (F) of the request — `log L_n = o(k_n γ_n²/B_n⁴)`,
`δ_n → 0`, `m_n → 0` and `48 B_n²/k_n < γ_n` eventually imply `H_n → 0` — is
**false** as stated; `exact_sbvH2_bound_not_tendsto_zero_without_divergence`
below gives the smallest explicit counterexample (`L_n ≡ 1`, so
`log L_n ≡ 0 = o(·)` for free, while `k_n γ_n²/B_n⁴` stays bounded and the
bound stays a fixed positive constant).  The missing hypothesis is precisely
the divergence `k_n γ_n²/B_n⁴ → ∞` of the exponential rate, which is what
`log L_n = o(k_n γ_n²/B_n⁴)` is intended to be measured against.  The
corrected corollary `finiteGridCART_exact_sbvH2_tendsto_zero` adds it. -/

section Asymptotics

open Filter Topology

/-- **(F)** Asymptotic corollary.  Along a sequence of finite-grid models
indexed by `n`, write `A n = k n * γ n ^ 2 / B n ^ 4` for the exponential rate
of the margin-failure bound of Part (B).  If

* `H n` is nonnegative and satisfies the bound of
  `finiteGridCART_exact_sbvH2_bound`, i.e.
  `H n ≤ 4 (2 L n exp(-k n γ n²/(1152 B n⁴)) + δ n + m n)²`;
* `A n → ∞` (the exponential rate diverges);
* `log (L n) / A n → 0` (i.e. `log L n = o(A n)`, the requested
  candidate-count condition);
* `δ n → 0` and `m n → 0`,

then `H n → 0`.  The hypotheses `1 ≤ L n` and `0 < B n` make `log (L n)` and
the rate meaningful.  This is the response-stability (H2) channel only. -/
theorem finiteGridCART_exact_sbvH2_tendsto_zero
    (H L kk gam Bn dl mm : ℕ → ℝ)
    (hL1 : ∀ n, 1 ≤ L n) (hBpos : ∀ n, 0 < Bn n)
    (hHnn : ∀ n, 0 ≤ H n)
    (hHbd : ∀ n, H n ≤
      4 * (2 * L n * Real.exp (-(kk n * gam n ^ 2) / (1152 * Bn n ^ 4)) + dl n + mm n) ^ 2)
    (hA : Tendsto (fun n => kk n * gam n ^ 2 / Bn n ^ 4) atTop atTop)
    (hlog : Tendsto (fun n => Real.log (L n) / (kk n * gam n ^ 2 / Bn n ^ 4)) atTop (𝓝 0))
    (hdl : Tendsto dl atTop (𝓝 0)) (hmm : Tendsto mm atTop (𝓝 0)) :
    Tendsto H atTop (𝓝 0) := by
  set A : ℕ → ℝ := fun n => kk n * gam n ^ 2 / Bn n ^ 4 with hAdef
  have hex : ∀ n, -(kk n * gam n ^ 2) / (1152 * Bn n ^ 4) = -(A n) / 1152 := by
    intro n
    have hB4 : (Bn n) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt (hBpos n))
    rw [hAdef]
    field_simp
  set g : ℕ → ℝ := fun n => Real.log (L n) - A n / 1152 with hg
  have hApos : ∀ᶠ n in atTop, 0 < A n := hA.eventually_gt_atTop 0
  have hu : ∀ᶠ n in atTop, Real.log (L n) / A n ≤ 1 / 2304 :=
    hlog.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 2304))
  have hgle : ∀ᶠ n in atTop, g n ≤ -(A n) / 2304 := by
    filter_upwards [hApos, hu] with n hpos hun
    have hlogle : Real.log (L n) ≤ A n / 2304 := by
      rw [div_le_iff₀ hpos] at hun; linarith [hun]
    simp only [hg]
    rw [neg_div]
    linarith
  have hbot : Tendsto (fun n => -(A n) / 2304) atTop atBot := by
    have h1 : Tendsto (fun n => A n / 2304) atTop atTop := hA.atTop_div_const (by norm_num)
    have h2 := tendsto_neg_atTop_atBot.comp h1
    have he : (fun n => -(A n) / 2304) = fun n => -(A n / 2304) := by
      funext n; rw [neg_div]
    rw [he]; exact h2
  have hgbot : Tendsto g atTop atBot := tendsto_atBot_mono' _ hgle hbot
  have hexp : Tendsto (fun n => Real.exp (g n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hgbot
  have hbeta : ∀ n, 2 * L n * Real.exp (-(kk n * gam n ^ 2) / (1152 * Bn n ^ 4))
      = 2 * Real.exp (g n) := by
    intro n
    have hLpos : 0 < L n := lt_of_lt_of_le one_pos (hL1 n)
    rw [hex n]
    simp only [hg, Real.exp_sub, Real.exp_log hLpos, neg_div, Real.exp_neg]
    field_simp
  have hbnd : Tendsto
      (fun n => 4 * (2 * L n * Real.exp (-(kk n * gam n ^ 2) / (1152 * Bn n ^ 4))
        + dl n + mm n) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => 2 * Real.exp (g n) + dl n + mm n) atTop (𝓝 0) := by
      simpa using ((hexp.const_mul 2).add hdl).add hmm
    have h2 := (h0.pow 2).const_mul 4
    simp only [hbeta]
    simpa using h2
  exact squeeze_zero hHnn hHbd hbnd

/-- The divergence hypothesis `k n γ n²/B n⁴ → ∞` in
`finiteGridCART_exact_sbvH2_tendsto_zero` cannot be dropped.  Smallest explicit
counterexample: take `L n = 1` (so `log (L n) = 0` and the requested condition
`log L n = o(k n γ n²/B n⁴)` holds trivially), `k n = 1`, `B n = 1`,
`γ n = 49` (so `48 B n²/k n = 48 < 49 = γ n`, the required grid condition),
`δ n = m n = 0`, and let `H n` equal the resulting bound, a fixed positive
constant.  All hypotheses of the literal statement (F) hold, yet `H n` does not
tend to `0`. -/
theorem exact_sbvH2_bound_not_tendsto_zero_without_divergence :
    ∃ H L kk gam Bn dl mm : ℕ → ℝ,
      (∀ n, 1 ≤ L n) ∧ (∀ n, 0 < kk n) ∧ (∀ n, 0 < Bn n) ∧ (∀ n, 0 < gam n) ∧
      (∀ n, 48 * Bn n ^ 2 / kk n < gam n) ∧
      (∀ n, 0 ≤ dl n) ∧ (∀ n, 0 ≤ mm n) ∧ (∀ n, 0 ≤ H n) ∧
      (∀ n, H n ≤
        4 * (2 * L n * Real.exp (-(kk n * gam n ^ 2) / (1152 * Bn n ^ 4)) + dl n + mm n) ^ 2) ∧
      Tendsto (fun n => Real.log (L n) / (kk n * gam n ^ 2 / Bn n ^ 4)) atTop (𝓝 0) ∧
      Tendsto dl atTop (𝓝 0) ∧ Tendsto mm atTop (𝓝 0) ∧
      ¬ Tendsto H atTop (𝓝 0) := by
  refine ⟨fun _ => 4 * (2 * Real.exp (-(2401 : ℝ) / 1152)) ^ 2, fun _ => 1, fun _ => 1,
    fun _ => 49, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => le_refl 1, fun _ => one_pos,
    fun _ => one_pos, fun _ => by norm_num, fun _ => by norm_num, fun _ => le_refl 0,
    fun _ => le_refl 0, fun _ => by positivity, fun n => ?_, ?_, tendsto_const_nhds,
    tendsto_const_nhds, ?_⟩
  · norm_num
  · have hcst : (fun n : ℕ => Real.log (1:ℝ) / ((1:ℝ) * (49:ℝ) ^ 2 / (1:ℝ) ^ 4))
        = fun _ : ℕ => (0:ℝ) := by
      funext n; simp
    rw [hcst]
    exact tendsto_const_nhds
  · intro hcon
    have h : (0:ℝ) = 4 * (2 * Real.exp (-(2401 : ℝ) / 1152)) ^ 2 :=
      tendsto_nhds_unique hcon tendsto_const_nhds
    have hpos : (0:ℝ) < 4 * (2 * Real.exp (-(2401 : ℝ) / 1152)) ^ 2 := by positivity
    exact absurd h (ne_of_lt hpos)

end Asymptotics

section Axioms

#print axioms BRTC.CART.FiniteMcDiarmid.measure_two_sided_tail_le
#print axioms finiteGridCART_marginFailure_prob_le
#print axioms splits_stable_off_marginFailure
#print axioms abs_connection_change_le_region
#print axioms psiCond_osc_le_of_pair_locality
#print axioms finiteGridCART_exact_sbvH2_bound
#print axioms finiteGridCART_exact_sbvH2_tendsto_zero
#print axioms exact_sbvH2_bound_not_tendsto_zero_without_divergence

end Axioms

end BRTC.CART.FiniteGrid
