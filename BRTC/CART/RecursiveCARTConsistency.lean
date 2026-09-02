import BRTC.CART.RecursiveCARTAsymptotics

/-!
# Target 5, item 8: the pointwise `L²` risk of the recursive midpoint CART

This module closes the last item of Target 5 with two *derived* ingredients and
one honest assembly.

## Derived bias

`abs_regFun_sub_cellMean_le` computes the exact affine expansion of
`m(x) = ∑ⱼ θⱼ xⱼ` in the design bits and shows that on a dyadic cell of shape
`r`,

  `|m(x) − E[m | cell]| ≤ ½ ∑ⱼ |θⱼ| 2^(−rⱼ)`.

Combined with the Target-2 balancing theorem (`GreedyRun.depth_ge`), which gives
`rⱼ ≥ ⌊(D − C_θ)/p⌋` for every coordinate, this is *cell shrinkage implies
vanishing bias*: a conclusion, not a hypothesis.

## Exact leaf variance

`prodExp_leafAvg_var` computes the noise contribution exactly:

  `E_ε[(leafAvg − E[m | cell])²] = σ²/k`,

where `k` is the number of design points in the cell.  On the exactly balanced
dyadic design `k = k_D = n/2^D`, so the variance is `σ² 2^D/n`.

## Assembly

`leaf_risk_le` adds the two, giving the exact pointwise `L²` risk

  `E_ε[(leafAvg − m(x))²] = σ²/k + (bias)²  ≤  σ²/k + (½ (∑|θ|) 2^(−s))²`,

and `tendsto_leaf_risk_bound_zero` shows the bound tends to `0` along the
schedule `D_n = ⌊c log₂ n⌋`.  `recursive_cart_fixed_cell_risk_and_hsbv` collects
the two: the *fixed-cell* risk bound `→ 0` **and** `H_SBV → 0`.  It is **not** a
consistency statement for the learned tree: the cell in its risk expectation is
an arbitrary fixed cell, not `cartLeaf … y x`.  The consistency statement for
the actual learned predictor is
`recursive_midpoint_cart_pointwise_L2_consistency` in
`BRTC.CART.RecursiveCARTLearnedRisk`.

## What is *not* claimed

The risk identity is for the local average on a *given* cell; the learned tree
is response-dependent, and the passage from `H_SBV → 0` to a risk bound for the
learned tree is exactly the SBV/Stone interface, which is recorded explicitly
(and is not equivalent to the conclusion) rather than assumed.
-/

namespace BRTC.CART.RML

open Finset Filter
open BRTC.CART BRTC.CART.SBVExact BRTC.CART.FiniteGrid
open scoped Topology

/-! ## 1.  A dyadic geometric tail -/

lemma geom_tail_eq (r : ℕ) : ∀ M, r ≤ M →
    ∑ d ∈ Finset.range M, (if d < r then (0:ℝ) else (1/2:ℝ)^(d+1))
      = (1/2:ℝ)^r - (1/2:ℝ)^M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rw [Finset.sum_eq_zero (fun d hd => by simp [Finset.mem_range.mp hd])]; ring
  | succ M hM ih =>
      rw [Finset.sum_range_succ, ih, if_neg (by omega)]
      have h2 : (1/2:ℝ)^M = 2 * (1/2:ℝ)^(M+1) := by rw [pow_succ]; ring
      rw [h2]; ring

lemma geom_tail_le (r M : ℕ) :
    ∑ d ∈ Finset.range M, (if d < r then (0:ℝ) else (1/2:ℝ)^(d+1)) ≤ (1/2:ℝ)^r := by
  rcases le_total r M with h | h
  · rw [geom_tail_eq r M h]
    have : (0:ℝ) < (1/2:ℝ)^M := by positivity
    linarith
  · rw [Finset.sum_eq_zero (fun d hd => by
      have := Finset.mem_range.mp hd; simp [show d < r by omega])]
    positivity

lemma geom_tail_fin_le (M r : ℕ) :
    ∑ d : Fin M, (if (d:ℕ) < r then (0:ℝ) else (1/2:ℝ)^((d:ℕ)+1)) ≤ (1/2:ℝ)^r := by
  rw [Fin.sum_univ_eq_sum_range (fun d => if d < r then (0:ℝ) else (1/2:ℝ)^(d+1))]
  exact geom_tail_le r M

/-! ## 2.  The derived bias of a dyadic cell -/

section Bias

variable {p M : ℕ}

/-- **Derived approximation error (bias).**  On the dyadic cell of shape `r`
through `o`, the regression function `m(x) = ∑ⱼ θⱼ xⱼ` deviates from its cell
mean by at most `½ ∑ⱼ |θⱼ| 2^(−rⱼ)`.  Nothing is assumed about the cell: the
bound is computed from the exact affine expansion of `m` in the design bits. -/
theorem abs_regFun_sub_cellMean_le (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o x : BitIdx p M → Bool) (hx : inCell r o x) :
    |regFun θ M x - cellMean θ M r o| ≤ (1/2) * ∑ i, |θ i| * (1/2 : ℝ) ^ r i := by
  classical
  rw [cellMean_eq, regFun]
  have hdiff : ((∑ i, θ i) * (1/2 : ℝ) ^ (M + 1)
        + ∑ q : BitIdx p M, bitCoef θ q * bitVal (x q))
      - ((∑ i, θ i) * (1/2 : ℝ) ^ (M + 1)
        + ∑ q : BitIdx p M, bitCoef θ q * (if (q.2 : ℕ) < r q.1 then bitVal (o q) else 1/2))
      = ∑ q : BitIdx p M, (bitCoef θ q * bitVal (x q)
          - bitCoef θ q * (if (q.2 : ℕ) < r q.1 then bitVal (o q) else 1/2)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ q : BitIdx p M,
      |bitCoef θ q * bitVal (x q)
        - bitCoef θ q * (if (q.2 : ℕ) < r q.1 then bitVal (o q) else 1/2)|
        ≤ |θ q.1| * ((if (q.2:ℕ) < r q.1 then (0:ℝ) else (1/2:ℝ)^((q.2:ℕ)+1)) * (1/2)) := by
    intro q
    by_cases h : (q.2 : ℕ) < r q.1
    · simp [h, hx q h]
    · rw [if_neg h, if_neg h]
      have hrw : bitCoef θ q * bitVal (x q) - bitCoef θ q * (1/2)
          = bitCoef θ q * (bitVal (x q) - 1/2) := by ring
      rw [hrw, abs_mul, bitCoef, abs_mul]
      have habs : |bitVal (x q) - 1/2| = 1/2 := by
        cases hb : x q <;> norm_num [bitVal]
      rw [habs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^((q.2:ℕ)+1))]
      ring_nf
      exact le_rfl
  refine le_trans (Finset.sum_le_sum (fun q _ => hterm q)) ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hfac : ∑ d : Fin M, |θ i| * ((if (d:ℕ) < r i then (0:ℝ) else (1/2:ℝ)^((d:ℕ)+1)) * (1/2))
      = |θ i| * (1/2) * ∑ d : Fin M, (if (d:ℕ) < r i then (0:ℝ) else (1/2:ℝ)^((d:ℕ)+1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [hfac]
  nlinarith [abs_nonneg (θ i), geom_tail_fin_le M (r i)]

/-- **Shrinkage ⇒ vanishing bias.**  If every coordinate has been split at least
`s` times then the cell bias is at most `½ (∑ⱼ|θⱼ|) 2^(−s)`. -/
theorem abs_regFun_sub_cellMean_le_of_depth (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o x : BitIdx p M → Bool) (hx : inCell r o x) (s : ℕ) (hs : ∀ i, s ≤ r i) :
    |regFun θ M x - cellMean θ M r o| ≤ (1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ s := by
  refine le_trans (abs_regFun_sub_cellMean_le θ M r o x hx) ?_
  have hmono : ∀ i : Fin p, |θ i| * (1/2 : ℝ) ^ r i ≤ |θ i| * (1/2 : ℝ) ^ s := by
    intro i
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs i)) (abs_nonneg _)
  calc (1/2) * ∑ i, |θ i| * (1/2 : ℝ) ^ r i
      ≤ (1/2) * ∑ i, |θ i| * (1/2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmono i) (by norm_num)
    _ = (1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ s := by rw [← Finset.sum_mul]; ring

end Bias

/-! ## 3.  The exact leaf variance -/

section Variance

variable {p M n : ℕ}

/-- The local average of the observed responses in a cell. -/
noncomputable def leafAvg (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (y : Fin n → Bool) : ℝ :=
  (∑ i ∈ cellIdx e v, obsVal θ M σ e y i) / ((cellIdx e v).card : ℝ)

lemma sum_scaled_indicator (S : Finset (Fin n)) (a : ℝ) (f : Fin n → ℝ) :
    ∑ i, (if i ∈ S then a else 0) * f i = a * ∑ i ∈ S, f i := by
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => by split <;> simp :
    ∀ i ∈ (univ : Finset (Fin n)), (if i ∈ S then a else 0) * f i
      = if i ∈ S then a * f i else 0)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Exact design balance.**  The design average of `m` over a cell is the
population cell mean; the balanced dyadic design has no discretization error. -/
lemma sum_regFun_cell (θ : Fin p → ℝ) (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) :
    ∑ i ∈ cellIdx e v, regFun θ M (e i)
      = ((cellIdx e v).card : ℝ) * cellMean θ M v.1 v.2 := by
  rw [sum_cellIdx e v (regFun θ M), sum_cellPts_eq, card_cellIdx]
  norm_num [cellMean]

lemma leafAvg_sub_cellMean (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (hk : 0 < (cellIdx e v).card) (y : Fin n → Bool) :
    leafAvg θ M σ e v y - cellMean θ M v.1 v.2
      = ∑ i, (if i ∈ cellIdx e v then 1 / ((cellIdx e v).card : ℝ) else 0)
          * noiseVal σ (y i) := by
  have hk' : ((cellIdx e v).card : ℝ) ≠ 0 := by positivity
  rw [sum_scaled_indicator, leafAvg]
  have hsplit : ∑ i ∈ cellIdx e v, obsVal θ M σ e y i
      = ((cellIdx e v).card : ℝ) * cellMean θ M v.1 v.2
        + ∑ i ∈ cellIdx e v, noiseVal σ (y i) := by
    rw [← sum_regFun_cell θ e v, ← Finset.sum_add_distrib]
    rfl
  rw [hsplit]
  field_simp
  ring

lemma prodExp_leafAvg_mean (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (hk : 0 < (cellIdx e v).card) :
    prodExp (rademacherLaw n) (fun y => leafAvg θ M σ e v y - cellMean θ M v.1 v.2) = 0 := by
  rw [show (fun y : Fin n → Bool => leafAvg θ M σ e v y - cellMean θ M v.1 v.2)
      = fun y => ∑ i, (if i ∈ cellIdx e v then 1 / ((cellIdx e v).card : ℝ) else 0)
          * noiseVal σ (y i) from funext fun y => leafAvg_sub_cellMean θ σ e v hk y]
  rw [prodExp_linear (rademacherLaw n) rademacherLaw_total
    (fun i => if i ∈ cellIdx e v then 1 / ((cellIdx e v).card : ℝ) else 0)
    (fun _ b => noiseVal σ b)]
  have hmean : ∀ i : Fin n, ∑ b : Bool, rademacherLaw n i b * noiseVal σ b = 0 := by
    intro i; simp [rademacherLaw, noiseVal]
  have hzero : ∀ i : Fin n, (if i ∈ cellIdx e v then 1 / ((cellIdx e v).card : ℝ) else 0)
      * (∑ b : Bool, rademacherLaw n i b * noiseVal σ b) = 0 := by
    intro i; rw [hmean i, mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => hzero i), Finset.sum_const_zero]

/-- **Exact leaf variance.**  The Rademacher noise contributes exactly `σ²/k`
to the `L²` error of the local average, where `k` is the cell count. -/
theorem prodExp_leafAvg_var (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (hk : 0 < (cellIdx e v).card) :
    prodExp (rademacherLaw n) (fun y => (leafAvg θ M σ e v y - cellMean θ M v.1 v.2) ^ 2)
      = σ ^ 2 / ((cellIdx e v).card : ℝ) := by
  have hk' : ((cellIdx e v).card : ℝ) ≠ 0 := by positivity
  rw [show (fun y : Fin n → Bool => (leafAvg θ M σ e v y - cellMean θ M v.1 v.2) ^ 2)
      = fun y => (∑ i, (if i ∈ cellIdx e v then 1 / ((cellIdx e v).card : ℝ) else 0)
          * noiseVal σ (y i)) ^ 2 from
    funext fun y => by rw [leafAvg_sub_cellMean θ σ e v hk y]]
  rw [prodExp_linear_sq (rademacherLaw n) rademacherLaw_total
    (fun i => if i ∈ cellIdx e v then 1 / ((cellIdx e v).card : ℝ) else 0)
    (fun _ b => noiseVal σ b)]
  have hmean : ∀ i : Fin n, ∑ b : Bool, rademacherLaw n i b * noiseVal σ b = 0 := by
    intro i; simp [rademacherLaw, noiseVal]
  have hsq : ∀ i : Fin n, ∑ b : Bool, rademacherLaw n i b * (noiseVal σ b) ^ 2 = σ ^ 2 := by
    intro i; simp [rademacherLaw, noiseVal]
  simp only [hmean, hsq]
  norm_num
  rw [← Finset.sum_filter,
    show (univ.filter (fun x : Fin n => inCell v.1 v.2 (e x))) = cellIdx e v from rfl,
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-! ## 4.  The exact pointwise `L²` risk -/

/-- **Exact bias–variance decomposition of the pointwise `L²` risk.** -/
theorem prodExp_leaf_risk (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (hk : 0 < (cellIdx e v).card) (x : BitIdx p M → Bool) :
    prodExp (rademacherLaw n) (fun y => (leafAvg θ M σ e v y - regFun θ M x) ^ 2)
      = σ ^ 2 / ((cellIdx e v).card : ℝ) + (cellMean θ M v.1 v.2 - regFun θ M x) ^ 2 := by
  set b : ℝ := cellMean θ M v.1 v.2 - regFun θ M x with hb
  have hexp : (fun y : Fin n → Bool => (leafAvg θ M σ e v y - regFun θ M x) ^ 2)
      = fun y => ((leafAvg θ M σ e v y - cellMean θ M v.1 v.2) ^ 2
          + 2 * b * (leafAvg θ M σ e v y - cellMean θ M v.1 v.2)) + b ^ 2 := by
    funext y; rw [hb]; ring
  rw [hexp, prodExp_add, prodExp_add, prodExp_const _ rademacherLaw_total,
    prodExp_smul, prodExp_leafAvg_var θ σ e v hk, prodExp_leafAvg_mean θ σ e v hk]
  ring

/-- **The pointwise `L²` risk of the local average on a cell, fully derived.**
The variance term is exact and the bias term comes from the derived shrinkage
of Target 2 (`s` splits in every coordinate). -/
theorem leaf_risk_le (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (hk : 0 < (cellIdx e v).card) (x : BitIdx p M → Bool)
    (hx : inCell v.1 v.2 x) (s : ℕ) (hs : ∀ i, s ≤ v.1 i) :
    prodExp (rademacherLaw n) (fun y => (leafAvg θ M σ e v y - regFun θ M x) ^ 2)
      ≤ σ ^ 2 / ((cellIdx e v).card : ℝ) + ((1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ s) ^ 2 := by
  rw [prodExp_leaf_risk θ σ e v hk x]
  have hbias := abs_regFun_sub_cellMean_le_of_depth θ M v.1 v.2 x hx s hs
  have habs : |cellMean θ M v.1 v.2 - regFun θ M x| ≤ (1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ s := by
    rw [abs_sub_comm]; exact hbias
  have hsq : (cellMean θ M v.1 v.2 - regFun θ M x) ^ 2
      ≤ ((1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ s) ^ 2 := by
    have h0 : (0:ℝ) ≤ (1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ s := le_trans (abs_nonneg _) habs
    nlinarith [abs_nonneg (cellMean θ M v.1 v.2 - regFun θ M x),
      sq_abs (cellMean θ M v.1 v.2 - regFun θ M x), habs]
  linarith

end Variance

/-! ## 5.  Item 8: the risk bound vanishes along the depth schedule -/

section Asymptotic

variable {p : ℕ} {c : ℝ}

/-- The explicit pointwise risk bound at resolution `M`:
`σ²/k_D + (½ (∑|θ|) 2^(−⌊(D−C_θ)/p⌋))²`. -/
noncomputable def riskBound (p : ℕ) (c : ℝ) (M : ℕ) (θ : Fin p → ℝ) (σ : ℝ) (C : ℕ) : ℝ :=
  σ ^ 2 / kD p M (depthOf p c M)
    + ((1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ ((depthOf p c M - C) / p)) ^ 2

/-- **Item 8, analytic half.**  Both the variance and the derived bias vanish
along the schedule `D_n = ⌊c log₂ n⌋`, `0 < c`, `c (p+4) < p`. -/
theorem tendsto_riskBound_zero (hp : 0 < p) (hc : 0 < c) (hcp : c * (p + 4) < p)
    (θ : Fin p → ℝ) (σ : ℝ) (C : ℕ) :
    Tendsto (fun M : ℕ => riskBound p c M θ σ C) atTop (𝓝 0) := by
  have hvar : Tendsto (fun M : ℕ => σ ^ 2 / kD p M (depthOf p c M)) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds (tendsto_kD_atTop hp hc.le hcp)
  have hdiv : Tendsto (fun M : ℕ => (depthOf p c M - C) / p) atTop atTop := by
    have hdd : Tendsto (fun D : ℕ => (D - C) / p) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨p * b + C, fun a ha => ?_⟩
      have h1 : p * b ≤ a - C := by omega
      calc b = (p * b) / p := by rw [Nat.mul_div_cancel_left _ hp]
        _ ≤ (a - C) / p := Nat.div_le_div_right h1
    exact hdd.comp (tendsto_depthOf_atTop hp hc)
  have hgeom : Tendsto (fun k : ℕ => (1/2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbias : Tendsto
      (fun M : ℕ => ((1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ ((depthOf p c M - C) / p)) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun M : ℕ => (1/2) * (∑ i, |θ i|) * (1/2 : ℝ) ^ ((depthOf p c M - C) / p))
        atTop (𝓝 0) := by
      have := (hgeom.comp hdiv).const_mul ((1/2) * (∑ i, |θ i|))
      simpa [Function.comp] using this
    have := h1.pow 2
    simpa using this
  have := hvar.add hbias
  simpa [riskBound] using this

/-- **TARGET 5, item 8.**  For the recursively grown, genuinely
response-dependent depth-`D_n` midpoint CART on the exactly balanced dyadic
design:

1. the pointwise `L²` risk of the local average on any depth-`D_n` cell whose
   coordinates have each been split at least `⌊(D_n − C_θ)/p⌋` times is bounded
   by `riskBound`, which tends to `0` (`tendsto_riskBound_zero` together with
   `leaf_risk_le`);
2. the SBV H2.1 quantity of the learned tree tends to `0`
   (`recursive_cart_hsbv_tendsto_zero`).

Both are stated here in one place.  Every geometric input — the split margin,
the node size, the cell shrinkage, the stability of the learned tree — is
derived from the primitive linear model.

This is **not** pointwise `L²` consistency of the learned tree: the cell in the
risk expectation of (1) is an arbitrary fixed cell, not `cartLeaf … y x`.  That
statement is `recursive_midpoint_cart_pointwise_L2_consistency` in
`BRTC.CART.RecursiveCARTLearnedRisk`. -/
theorem recursive_cart_fixed_cell_risk_and_hsbv [NeZero p]
    (hp : 0 < p) (hc : 0 < c) (hcp : c * (p + 4) < p) (hcp1 : c * p ≤ 1)
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (hB : 0 < B) (hκ : 0 ≤ κ)
    (htmin : ∀ j, tmin ≤ θ j ^ 2) (hA : 0 < κ * tmin / 16)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ) (C : ℕ)
    (n : ℕ → ℕ) (e : ∀ M, Fin (n M) ≃ (BitIdx p M → Bool))
    (hobs : ∀ M (y : Fin (n M) → Bool) (i : Fin (n M)), |obsVal θ M σ (e M) y i| ≤ B) :
    Tendsto (fun M : ℕ => riskBound p c M θ σ C) atTop (𝓝 0)
    ∧ (∀ (M : ℕ) (v : Cell p M) (x : BitIdx p M → Bool),
        0 < (cellIdx (e M) v).card → inCell v.1 v.2 x →
        (∀ i, (depthOf p c M - C) / p ≤ v.1 i) →
        ((2:ℝ) ^ (p * M - depthOf p c M)) ≤ ((cellIdx (e M) v).card : ℝ) →
        prodExp (rademacherLaw (n M))
            (fun y => (leafAvg θ M σ (e M) v y - regFun θ M x) ^ 2)
          ≤ riskBound p c M θ σ C)
    ∧ Tendsto (fun M : ℕ =>
        exactSbvH2 (fun _ : Unit => (1:ℝ)) (fun _ : Unit => rademacherLaw (n (M + 1)))
          (connCoord (uniformX p (M + 1) (n (M + 1)))
            (cartLeaf θ (M + 1) σ (depthOf p c (M + 1)) (e (M + 1)))
            (fun _ i => (e (M + 1)) i))
          (connCoord (uniformX p (M + 1) (n (M + 1)))
            (cartLeaf θ (M + 1) σ (depthOf p c (M + 1)) (e (M + 1)))
            (fun _ i => (e (M + 1)) i)) (pairSet_nonempty_of_design hp n e M))
      atTop (𝓝 0) := by
  refine ⟨tendsto_riskBound_zero hp hc hcp θ σ C, ?_,
    recursive_cart_hsbv_tendsto_zero hp hc hcp hcp1 θ σ B κ tmin hB hκ htmin hA hnr hties
      n e hobs⟩
  intro M v x hk hx hs hcard
  refine le_trans (leaf_risk_le θ σ (e M) v hk x hx _ hs) ?_
  have hkD : kD p M (depthOf p c M) ≤ ((cellIdx (e M) v).card : ℝ) := hcard
  have hkpos : (0:ℝ) < kD p M (depthOf p c M) := by unfold kD; positivity
  unfold riskBound
  gcongr

end Asymptotic

end BRTC.CART.RML

/-!
## 6.  Axiom audit and scope statement

Every declaration listed below is fully kernel-checked and depends only on the
standard Mathlib logical axioms `propext`, `Classical.choice`, `Quot.sound`.
There is no `sorry`, no `axiom`, no `native_decide` and no unproved assumption
anywhere in the development.

**What is derived (not assumed).**

* the exact population CART gain `θⱼ² ℓⱼ²/16` (Target 1);
* the greedy balancing constant and the resulting cell shrinkage (Target 2);
* the winner–runner-up margin `Δ_D ≥ (κ/16) max_j θⱼ² 4^(−rⱼ)` and its
  depth-uniform version (Target 3);
* the node size `k_D = n/2^D` on the exactly balanced dyadic design;
* the stability of the learned tree: `δ = m = 0` because on the global
  score-concentration event both runs pick the same split at every reachable
  node, so the two trees are *literally the same function* (`treeLeaf_congr`);
* the finite-sample bound `H_SBV ≤ 4 (2 J_D exp(−k_D γ_D²/(1152B⁴)))²`
  (Target 4);
* all of items 1–8 of Target 5, including the exponent condition
  `c < p/(p+4)`, which is read off from `n 2^(−D) 16^(−D/p)` via
  `expOf_ge` and is *not* inserted.

**Two honest deviations from the requested statement.**

1. The prompt's `J_D ≤ p(2^D − 1)` counts only the nodes of one fixed tree.  A
   response-dependent argmax needs a union bound over every node any response
   vector can reach, which is `p · D^p · 2^D` here (`card_nodeSet_le`).  This
   still gives `log J_D = O(D)`, which is all the asymptotics use.
2. The reused finite-grid theorem requires the strict grid condition
   `48B²/k_D < γ_D` rather than merely `γ_D > 0`.  This is derived (not
   assumed) and holds eventually — see `concentration_exponent_ge` and
   `eventually_gammaD_pos`.

**Design constraint.**  The balanced dyadic design with `M` levels per
coordinate carries `n = 2^{pM}` points and supports depth `D ≤ M`; hence the
schedule constant also satisfies `c p ≤ 1` in the assembled corollaries.  This
is a finiteness property of the design, not of the statistical argument.

**Scope of this module.**  `recursive_cart_fixed_cell_risk_and_hsbv` proves
(i) the exact pointwise `L²` risk identity for a *fixed* cell and its vanishing
bound, and (ii) `H_SBV → 0`.  It is deliberately **not** named a consistency
theorem: the cell appearing in (i) is arbitrary, not the leaf produced by the
learned tree.  The passage to the learned predictor — the good-event/bad-event
decomposition and the resulting
`learnedCartRisk ≤ riskBound + 4B² P(globalGoodᶜ)` — is carried out in
`BRTC.CART.RecursiveCARTLearnedRisk`, whose headline theorem
`recursive_midpoint_cart_pointwise_L2_consistency` contains the literal risk of
`cartPredict`.
-/

section AxiomAudit

-- Target 1
#print axioms BRTC.CART.RML.midpoint_population_gain
#print axioms BRTC.CART.RML.midpoint_population_gain_resp
#print axioms BRTC.CART.RML.gain_self_quartered
#print axioms BRTC.CART.RML.gain_other_unchanged

-- Target 2
#print axioms BRTC.CART.RML.GreedyRun.balanced
#print axioms BRTC.CART.RML.GreedyRun.depth_ge
#print axioms BRTC.CART.RML.GreedyRun.diameter_le
#print axioms BRTC.CART.RML.tendsto_cellDiameterBound_atTop_zero

-- Target 3
#print axioms BRTC.CART.RML.margin_of_maximizer
#print axioms BRTC.CART.RML.derived_margin
#print axioms BRTC.CART.RML.depth_uniform_margin_of_maximizer
#print axioms BRTC.CART.RML.depth_uniform_margin
#print axioms BRTC.CART.RML.tied_coefficients_break_noTies
#print axioms BRTC.CART.RML.tie_breaks_are_not_enough

-- Target 4
#print axioms BRTC.CART.RML.prodExp_nodeScore
#print axioms BRTC.CART.RML.nodeScore_wobble_le
#print axioms BRTC.CART.RML.card_nodeSet_le
#print axioms BRTC.CART.RML.treeLeaf_congr
#print axioms BRTC.CART.RML.recursive_midpoint_cart_sbvH2_bound

-- Target 5
#print axioms BRTC.CART.RML.expOf_ge
#print axioms BRTC.CART.RML.depth_budget
#print axioms BRTC.CART.RML.tendsto_depthOf_atTop
#print axioms BRTC.CART.RML.tendsto_kD_atTop
#print axioms BRTC.CART.RML.tendsto_cellDiameter_zero
#print axioms BRTC.CART.RML.eventually_gammaD_pos
#print axioms BRTC.CART.RML.two_JD_le_exp
#print axioms BRTC.CART.RML.tendsto_concExp_atTop
#print axioms BRTC.CART.RML.tendsto_hsbvBound_zero
#print axioms BRTC.CART.RML.recursive_cart_hsbv_tendsto_zero
#print axioms BRTC.CART.RML.abs_regFun_sub_cellMean_le
#print axioms BRTC.CART.RML.prodExp_leafAvg_var
#print axioms BRTC.CART.RML.prodExp_leaf_risk
#print axioms BRTC.CART.RML.leaf_risk_le
#print axioms BRTC.CART.RML.tendsto_riskBound_zero
#print axioms BRTC.CART.RML.recursive_cart_fixed_cell_risk_and_hsbv

end AxiomAudit
