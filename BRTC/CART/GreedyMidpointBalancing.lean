import Mathlib

/-!
# Deterministic geometry of the population midpoint-CART process

This module is the *deterministic tree geometry* layer.  Nothing probabilistic
appears here.

For an additive regression function `m(x) = ∑ⱼ θⱼ xⱼ` the exact population
normalized CART gain of the midpoint split in coordinate `j` at a dyadic cell
whose side length in coordinate `j` is `2^(-rⱼ)` equals
`θⱼ² 4^(-rⱼ)/16` (this identity is proved in
`BRTC.CART.MidpointDesignGain`).  Consequently the greedy population CART
process is *exactly* the following deterministic combinatorial process:

  `S_j(t) = θⱼ² 4^(−r_j(t))`,  at each step an index maximizing `S` is selected
  and its value is divided by four.

The results proved here are

* `GreedyRun.sum_r` — after `t` steps exactly `t` splits have been made;
* `GreedyRun.balanced` — the *balancing theorem*: at every time the split
  counts of any two coordinates differ by at most `K + 1`, where `4^K` bounds
  the ratio `max θ² / min θ²`;
* `GreedyRun.depth_ge` — hence every coordinate has been split at least
  `⌊(t − C_θ)/p⌋` times with `C_θ = p (K+1)`;
* `GreedyRun.diameter_le` and `tendsto_cellDiameterBound_atTop_zero` — hence
  the depth-`D` population cell has Euclidean diameter at most
  `√p · 2^(−⌊(D − C_θ)/p⌋)`, which tends to `0` as `D → ∞`.

Cell shrinkage is therefore a *conclusion* drawn from the coefficients `θ`,
not an assumption.
-/

namespace BRTC.CART.RML

open Finset Filter Topology

section Scores

variable {p : ℕ}

/-- The population score of coordinate `j` at a cell which has already been
split `r j` times in coordinate `j`: `S_j = θ_j² 4^(−r_j)`.  It is `16` times
the exact population CART gain of the midpoint split in coordinate `j`. -/
noncomputable def popScore (θ : Fin p → ℝ) (r : Fin p → ℕ) (j : Fin p) : ℝ :=
  θ j ^ 2 * (1 / 4 : ℝ) ^ r j

/-- The exact population normalized CART gain of the midpoint split in
coordinate `j`, as a function of the number of previous splits. -/
noncomputable def popGain (θ : Fin p → ℝ) (r : Fin p → ℕ) (j : Fin p) : ℝ :=
  popScore θ r j / 16

lemma popScore_pos {θ : Fin p → ℝ} (hθ : ∀ j, θ j ≠ 0) (r : Fin p → ℕ) (j : Fin p) :
    0 < popScore θ r j := by
  have hj := hθ j
  have h : (0:ℝ) < θ j ^ 2 := by positivity
  unfold popScore
  exact mul_pos h (by positivity)

lemma popScore_nonneg (θ : Fin p → ℝ) (r : Fin p → ℕ) (j : Fin p) :
    0 ≤ popScore θ r j := by
  unfold popScore; positivity

/-- Splitting coordinate `j` divides its population score by four. -/
theorem popScore_update_self (θ : Fin p → ℝ) (r : Fin p → ℕ) (j : Fin p) :
    popScore θ (Function.update r j (r j + 1)) j = popScore θ r j / 4 := by
  unfold popScore
  simp [Function.update_self, pow_succ]
  ring

/-- Splitting coordinate `j` leaves the population score of every other
coordinate unchanged. -/
theorem popScore_update_other (θ : Fin p → ℝ) (r : Fin p → ℕ) {i j : Fin p} (h : i ≠ j) :
    popScore θ (Function.update r j (r j + 1)) i = popScore θ r i := by
  unfold popScore
  rw [Function.update_of_ne h]

/-- Splitting coordinate `j` divides its population gain by four. -/
theorem popGain_update_self (θ : Fin p → ℝ) (r : Fin p → ℕ) (j : Fin p) :
    popGain θ (Function.update r j (r j + 1)) j = popGain θ r j / 4 := by
  unfold popGain; rw [popScore_update_self]; ring

/-- Splitting coordinate `j` leaves the population gains of the other
coordinates unchanged. -/
theorem popGain_update_other (θ : Fin p → ℝ) (r : Fin p → ℕ) {i j : Fin p} (h : i ≠ j) :
    popGain θ (Function.update r j (r j + 1)) i = popGain θ r i := by
  unfold popGain; rw [popScore_update_other θ r h]

end Scores

section Ratio

variable {p : ℕ}

/-- There is a natural number `K` with `4^K` dominating every ratio
`θ_j²/θ_i²`.  This is the only quantitative input of the balancing theorem,
and it depends on `θ` only through `max_j |θ_j| / min_j |θ_j|`. -/
theorem exists_ratio_exponent (hp : 0 < p) (θ : Fin p → ℝ) (hθ : ∀ j, θ j ≠ 0) :
    ∃ K : ℕ, ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2 := by
  classical
  have hne : (univ : Finset (Fin p)).Nonempty := by
    refine ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, -, hjmax⟩ := Finset.exists_max_image univ (fun j => θ j ^ 2) hne
  obtain ⟨imin, -, himin⟩ := Finset.exists_min_image univ (fun j => θ j ^ 2) hne
  have hposmin : 0 < θ imin ^ 2 := by
    have := hθ imin; positivity
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (θ jmax ^ 2 / θ imin ^ 2) (by norm_num : (1:ℝ) < 4)
  refine ⟨K, fun i j => ?_⟩
  have h1 : θ j ^ 2 ≤ θ jmax ^ 2 := hjmax j (Finset.mem_univ _)
  have h2 : θ imin ^ 2 ≤ θ i ^ 2 := himin i (Finset.mem_univ _)
  have h3 : θ jmax ^ 2 < 4 ^ K * θ imin ^ 2 := by
    rw [div_lt_iff₀ hposmin] at hK; linarith
  have h4 : (0:ℝ) < 4 ^ K := by positivity
  nlinarith

end Ratio

section GreedyProcess

variable {p : ℕ}

/-- A run of the greedy population midpoint-CART process on the coefficient
vector `θ`.

`r t` is the vector of split counts after `t` steps and `sel t` is the
coordinate selected at step `t`.  The only requirement on `sel` is that it
maximizes the current population score: *any* deterministic tie-breaking rule
gives a `GreedyRun`. -/
structure GreedyRun (p : ℕ) (θ : Fin p → ℝ) where
  /-- split counts after `t` steps -/
  r : ℕ → Fin p → ℕ
  /-- the coordinate selected at step `t` -/
  sel : ℕ → Fin p
  /-- the root cell is the unit cube -/
  init : ∀ j, r 0 j = 0
  /-- the selected coordinate maximizes the population score -/
  argmax : ∀ t j, popScore θ (r t) j ≤ popScore θ (r t) (sel t)
  /-- the selected coordinate is split -/
  step : ∀ t, r (t + 1) = Function.update (r t) (sel t) (r t (sel t) + 1)

namespace GreedyRun

variable {θ : Fin p → ℝ} (g : GreedyRun p θ)

/-- After `t` steps exactly `t` splits have been made in total. -/
theorem sum_r (t : ℕ) : ∑ j, g.r t j = t := by
  induction t with
  | zero => simp [g.init]
  | succ t ih =>
      have hsplit : ∑ j, g.r t j
          = g.r t (g.sel t) + ∑ j ∈ univ \ {g.sel t}, g.r t j := by
        rw [← Finset.sum_sdiff (Finset.subset_univ {g.sel t}), Finset.sum_singleton]
        omega
      rw [g.step t]
      rw [Finset.sum_update_of_mem (Finset.mem_univ (g.sel t))]
      omega

/-- Split counts never decrease. -/
theorem r_mono (t : ℕ) (j : Fin p) : g.r t j ≤ g.r (t + 1) j := by
  rw [g.step t]
  by_cases h : j = g.sel t
  · subst h; simp
  · rw [Function.update_of_ne h]

/-- One-step comparison: the coordinate selected at time `t` cannot be more
than `K` splits ahead of any other coordinate. -/
theorem sel_le (hθ : ∀ j, θ j ≠ 0) (K : ℕ) (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2)
    (t : ℕ) (i : Fin p) : g.r t (g.sel t) ≤ g.r t i + K := by
  by_contra hcon
  push_neg at hcon
  have h1 : g.r t i + K + 1 ≤ g.r t (g.sel t) := hcon
  set a := g.sel t
  have hposi : (0:ℝ) < θ i ^ 2 := by have := hθ i; positivity
  have hq : (1/4:ℝ) ^ (g.r t a) ≤ (1/4:ℝ) ^ (g.r t i + K + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
  have hθa : (0:ℝ) ≤ θ a ^ 2 := sq_nonneg _
  have hstep1 : popScore θ (g.r t) a ≤ θ a ^ 2 * (1/4:ℝ) ^ (g.r t i + K + 1) :=
    mul_le_mul_of_nonneg_left hq hθa
  have hstep2 : θ a ^ 2 * (1/4:ℝ) ^ (g.r t i + K + 1)
      ≤ (4 ^ K * θ i ^ 2) * (1/4:ℝ) ^ (g.r t i + K + 1) := by
    have hnn : (0:ℝ) ≤ (1/4:ℝ) ^ (g.r t i + K + 1) := by positivity
    exact mul_le_mul_of_nonneg_right (hK i a) hnn
  have hcalc : ((4:ℝ) ^ K * θ i ^ 2) * (1/4:ℝ) ^ (g.r t i + K + 1)
      = popScore θ (g.r t) i / 4 := by
    unfold popScore
    rw [pow_add, pow_add]
    have h4 : ((4:ℝ)) ^ K * (1/4:ℝ) ^ K = 1 := by
      rw [← mul_pow]; norm_num
    field_simp
    ring_nf
    nlinarith [h4, sq_nonneg (θ i)]
  have hmax := g.argmax t i
  have hpos : 0 < popScore θ (g.r t) i := popScore_pos hθ _ _
  rw [hcalc] at hstep2
  linarith

/-- **The balancing theorem.**  At every time `t`, the split counts of any two
coordinates differ by at most `K + 1`. -/
theorem balanced (hθ : ∀ j, θ j ≠ 0) (K : ℕ) (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2)
    (t : ℕ) (i j : Fin p) : g.r t j ≤ g.r t i + K + 1 := by
  induction t generalizing i j with
  | zero => simp [g.init]
  | succ t ih =>
      have hstep := g.step t
      by_cases hj : j = g.sel t
      · have h1 : g.r (t+1) j = g.r t (g.sel t) + 1 := by rw [hstep, hj]; simp
        by_cases hi : i = j
        · rw [hi]; omega
        · have hine : i ≠ g.sel t := by rw [← hj]; exact hi
          have h2 : g.r (t+1) i = g.r t i := by
            rw [hstep, Function.update_of_ne hine]
          have h3 := g.sel_le hθ K hK t i
          omega
      · have h1 : g.r (t+1) j = g.r t j := by
          rw [hstep, Function.update_of_ne hj]
        have h2 : g.r t i ≤ g.r (t+1) i := g.r_mono t i
        have h3 := ih i j
        omega

/-- **Quantitative balancing.**  With `C_θ = p (K + 1)`, every coordinate has
been selected at least `⌊(t − C_θ)/p⌋` times by time `t` (natural subtraction
and natural division). -/
theorem depth_ge (hp : 0 < p) (hθ : ∀ j, θ j ≠ 0) (K : ℕ)
    (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2) (t : ℕ) (i : Fin p) :
    (t - p * (K + 1)) / p ≤ g.r t i := by
  have hsum : ∑ j, g.r t j = t := g.sum_r t
  have hle : ∑ j, g.r t j ≤ ∑ _j : Fin p, (g.r t i + K + 1) :=
    Finset.sum_le_sum fun j _ => g.balanced hθ K hK t i j
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hexp : p * (g.r t i + K + 1) = p * g.r t i + p * (K + 1) := by ring
  have hstep : t - p * (K + 1) ≤ p * g.r t i := by omega
  calc (t - p * (K + 1)) / p ≤ (p * g.r t i) / p := Nat.div_le_div_right hstep
    _ = g.r t i := by rw [Nat.mul_div_cancel_left _ hp]

end GreedyRun

end GreedyProcess

section Diameter

variable {p : ℕ}

/-- The Euclidean diameter of an axis-parallel box with side lengths
`ℓ j = 2^(−r j)`. -/
noncomputable def cellDiameter (r : Fin p → ℕ) : ℝ :=
  Real.sqrt (∑ j, ((1/2 : ℝ) ^ r j) ^ 2)

/-- The explicit depth-`D` shrinkage bound:
`√p · 2^(−⌊(D − C_θ)/p⌋)`. -/
noncomputable def cellDiameterBound (p C q : ℕ) : ℝ :=
  Real.sqrt p * (1/2 : ℝ) ^ ((q - C) / p)

/-- **Cell shrinkage, derived.**  If every coordinate has been split at least
`s` times then the cell diameter is at most `√p · 2^(−s)`. -/
theorem cellDiameter_le (r : Fin p → ℕ) (s : ℕ) (h : ∀ j, s ≤ r j) :
    cellDiameter r ≤ Real.sqrt p * (1/2 : ℝ) ^ s := by
  have hterm : ∀ j : Fin p, ((1/2:ℝ) ^ r j) ^ 2 ≤ ((1/2:ℝ) ^ s) ^ 2 := by
    intro j
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (h j)
    have hnn : (0:ℝ) ≤ (1/2:ℝ) ^ r j := by positivity
    nlinarith
  have hsum : ∑ j, ((1/2:ℝ) ^ r j) ^ 2 ≤ (p : ℝ) * ((1/2:ℝ) ^ s) ^ 2 := by
    calc ∑ j, ((1/2:ℝ) ^ r j) ^ 2 ≤ ∑ _j : Fin p, ((1/2:ℝ) ^ s) ^ 2 :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (p : ℝ) * ((1/2:ℝ) ^ s) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc cellDiameter r ≤ Real.sqrt ((p : ℝ) * ((1/2:ℝ) ^ s) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt p * (1/2:ℝ) ^ s := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Depth-`D` cell shrinkage for the greedy population tree.** -/
theorem GreedyRun.diameter_le {θ : Fin p → ℝ} (g : GreedyRun p θ) (hp : 0 < p)
    (hθ : ∀ j, θ j ≠ 0) (K : ℕ) (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2) (D : ℕ) :
    cellDiameter (g.r D) ≤ cellDiameterBound p (p * (K + 1)) D :=
  cellDiameter_le _ _ fun j => g.depth_ge hp hθ K hK D j

/-- The depth-`D` shrinkage bound tends to `0`: the cells of the population
tree shrink. -/
theorem tendsto_cellDiameterBound_atTop_zero (p C : ℕ) (hp : 0 < p) :
    Tendsto (fun D => cellDiameterBound p C D) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun D : ℕ => (D - C) / p) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨p * b + C, fun a ha => ?_⟩
    have h1 : p * b ≤ a - C := by omega
    calc b = (p * b) / p := by rw [Nat.mul_div_cancel_left _ hp]
      _ ≤ (a - C) / p := Nat.div_le_div_right h1
  have hgeom : Tendsto (fun k : ℕ => (1/2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := (hgeom.comp hdiv).const_mul (Real.sqrt p)
  simpa [cellDiameterBound, Function.comp] using this

end Diameter

end BRTC.CART.RML
