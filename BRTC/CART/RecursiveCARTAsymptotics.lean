import BRTC.CART.RecursiveMidpointLinearCART

/-!
# Target 5: growing depth, derived exponent, and the vanishing H2.1 quantity

The depth schedule is `D_n = ⌊c log₂ n⌋` with `0 < c < p/(p+4)`.  The design of
`BRTC.CART.RecursiveMidpointLinearCART` has `n = 2^(pM)` observations, so
`log₂ n = pM` exactly and the schedule is

  `depthOf p c M = ⌊c · pM⌋`.

## Where the exponent `p/(p+4)` comes from

The concentration exponent of Target 4 is `k_D γ_D²`, and

  `k_D γ_D² ≍ n · 2^(−D) · 16^(−D/p)`,

whose base-2 exponent is

  `E(M) = pM − D − 4⌊D/p⌋`.

`expOf_ge` shows `E(M) ≥ (p − c(p+4)) M`, so the exponent diverges **iff**
`c(p+4) < p`, i.e. iff `c < p/(p+4)`.  This is derived, not assumed.

## Contents

* `depth_budget`, `expOf_ge` — the derivation of the exponent condition;
* `tendsto_depthOf_atTop`, `tendsto_expOf_atTop`, `tendsto_kD_atTop`,
  `tendsto_cellDiameter_zero` — items 1–3 of Target 5;
* `two_JD_le_exp` — item 5 (`log J_D = O(D)`), in exponentiated form;
* `eventually_gammaD_pos` — item 4;
* `tendsto_concentration_exponent_atTop` — item 6;
* `tendsto_hsbvBound_zero` and `recursive_cart_hsbv_tendsto_zero` — item 7.
-/

namespace BRTC.CART.RML

open Finset Filter
open BRTC.CART BRTC.CART.SBVExact BRTC.CART.FiniteGrid
open scoped Topology

/-! ## 1.  The depth schedule and the derived exponent -/

/-- The depth schedule `D_n = ⌊c log₂ n⌋` for `n = 2^(pM)`. -/
noncomputable def depthOf (p : ℕ) (c : ℝ) (M : ℕ) : ℕ := ⌊c * ((p * M : ℕ) : ℝ)⌋₊

/-- The base-`2` exponent of `n · 2^(−D) · 16^(−D/p)`. -/
noncomputable def expOf (p : ℕ) (c : ℝ) (M : ℕ) : ℕ :=
  p * M - depthOf p c M - 4 * (depthOf p c M / p)

section Schedule

variable {p : ℕ} {c : ℝ}

lemma depthOf_le (hc : 0 ≤ c) (M : ℕ) : (depthOf p c M : ℝ) ≤ c * (p * M : ℕ) :=
  Nat.floor_le (by positivity)

lemma depthOf_div_le (hp : 0 < p) (hc : 0 ≤ c) (M : ℕ) :
    ((depthOf p c M / p : ℕ) : ℝ) ≤ c * M := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine le_trans (Nat.cast_div_le) ?_
  rw [div_le_iff₀ hp']
  have h := depthOf_le (p := p) (c := c) hc M
  push_cast at h ⊢
  nlinarith [h]

/-- **The depth budget.**  If `c (p+4) ≤ p` then `D + 4⌊D/p⌋ ≤ pM`: the tree is
never deeper than the design resolution allows. -/
lemma depth_budget (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) ≤ p) (M : ℕ) :
    depthOf p c M + 4 * (depthOf p c M / p) ≤ p * M := by
  have h1 := depthOf_le (p := p) (c := c) hc M
  have h2 := depthOf_div_le (p := p) (c := c) hp hc M
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hr : ((depthOf p c M + 4 * (depthOf p c M / p) : ℕ) : ℝ) ≤ ((p * M : ℕ) : ℝ) := by
    push_cast at h1 h2 ⊢
    nlinarith [h1, h2, hM]
  exact_mod_cast hr

lemma depthOf_le_pM (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) ≤ p) (M : ℕ) :
    depthOf p c M ≤ p * M := by
  have := depth_budget hp hc hcp M; omega

/-- **The derived exponent.**  `E(M) ≥ (p − c(p+4)) M`; the concentration
exponent therefore diverges exactly when `c < p/(p+4)`. -/
lemma expOf_ge (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) ≤ p) (M : ℕ) :
    ((p : ℝ) - c * (p + 4)) * M ≤ (expOf p c M : ℝ) := by
  have hbud := depth_budget hp hc hcp M
  have h1 := depthOf_le (p := p) (c := c) hc M
  have h2 := depthOf_div_le (p := p) (c := c) hp hc M
  have hcast : (expOf p c M : ℝ)
      = ((p * M : ℕ) : ℝ) - ((depthOf p c M : ℕ) : ℝ) - 4 * ((depthOf p c M / p : ℕ) : ℝ) := by
    unfold expOf
    have hle1 : depthOf p c M ≤ p * M := by omega
    have hle2 : 4 * (depthOf p c M / p) ≤ p * M - depthOf p c M := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
    push_cast
    ring
  rw [hcast]
  push_cast at h1 h2 ⊢
  nlinarith [h1, h2]

/-- The exponent identity `E + 4⌊D/p⌋ = pM − D`. -/
lemma expOf_add (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) ≤ p) (M : ℕ) :
    expOf p c M + 4 * (depthOf p c M / p) = p * M - depthOf p c M := by
  have := depth_budget hp hc hcp M
  unfold expOf
  omega

/-- **Item 1.**  The depth diverges. -/
theorem tendsto_depthOf_atTop (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun M : ℕ => depthOf p c M) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((b : ℝ) / (c * p) + 1)
  refine ⟨N, fun M hM => ?_⟩
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hcp : (0:ℝ) < c * p := by positivity
  have hMN : (N:ℝ) ≤ M := Nat.cast_le.mpr hM
  have h1 : (b : ℝ) / (c * p) + 1 ≤ (M:ℝ) := le_trans hN hMN
  have h2 : (b : ℝ) ≤ c * ((p * M : ℕ) : ℝ) := by
    push_cast
    rw [div_add' _ _ _ (ne_of_gt hcp), div_le_iff₀ hcp] at h1
    nlinarith [h1]
  exact Nat.le_floor (by exact_mod_cast h2)

end Schedule

/-! ## 2.  Elementary analytic facts -/

lemma sq_le_two_pow (E : ℕ) (h : 4 ≤ E) : E ^ 2 ≤ 2 ^ E := by
  induction E with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> omega
    · have hih := ih (by omega)
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      nlinarith [hih]

lemma self_le_exp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

lemma tendsto_quadratic_atBot (a0 a1 a2 : ℝ) (ha2 : 0 < a2) :
    Tendsto (fun M : ℕ => a0 + a1 * (M:ℝ) - a2 * (M:ℝ)^2) atTop atBot := by
  refine tendsto_atBot.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((|a1| + |a0 - b| + 1)/a2 + 1)
  filter_upwards [eventually_ge_atTop N] with M hM
  have hMN : (N:ℝ) ≤ M := Nat.cast_le.mpr hM
  have hM1 : ((|a1| + |a0 - b| + 1)/a2 + 1) ≤ (M:ℝ) := le_trans hN hMN
  have hdiv : (|a1| + |a0 - b| + 1)/a2 * a2 = |a1| + |a0 - b| + 1 := by field_simp
  have hMpos : (1:ℝ) ≤ (M:ℝ) := by
    have h0 : (0:ℝ) ≤ (|a1| + |a0 - b| + 1)/a2 := by positivity
    linarith
  nlinarith [le_abs_self a1, le_abs_self (a0 - b), abs_nonneg a1, abs_nonneg (a0-b),
    mul_le_mul_of_nonneg_right hM1 (le_of_lt ha2)]

lemma quarter_two_pow (r : ℕ) : ((1/4:ℝ))^r * (2:ℝ)^(2*r) = 1 := by
  rw [pow_mul, ← mul_pow]; norm_num

lemma pow_split_four (n1 r E : ℕ) (h : E + 4 * r = n1) :
    (2:ℝ)^n1 * ((1/4:ℝ)^r)^2 = 2^E := by
  have hq := quarter_two_pow r
  have h4 : (2:ℝ)^(4*r) = ((2:ℝ)^(2*r))^2 := by
    rw [show (4*r : ℕ) = (2*r)*2 by ring, pow_mul]
  have hsq : ((2:ℝ)^(2*r))^2 * ((1/4:ℝ)^r)^2 = 1 := by
    rw [← mul_pow, mul_comm, hq, one_pow]
  rw [← h, pow_add, h4, mul_assoc, hsq, mul_one]

lemma pow_split_two (n1 r E : ℕ) (h : E + 4 * r = n1) :
    (2:ℝ)^n1 * (1/4:ℝ)^r = 2^E * 2^(2*r) := by
  have hq : (2:ℝ)^(2*r) * (1/4:ℝ)^r = 1 := by rw [mul_comm]; exact quarter_two_pow r
  have h4 : (2:ℝ)^(4*r) = (2:ℝ)^(2*r) * (2:ℝ)^(2*r) := by
    rw [← pow_add]; ring_nf
  rw [← h, pow_add, h4]
  linear_combination ((2:ℝ)^E * 2^(2*r)) * hq

/-- **Item 5, exponentiated.**  `2 J_D ≤ exp(2p + (p+1) D)`; in particular
`log J_D = O(D)`. -/
lemma two_JD_le_exp (p D : ℕ) :
    2 * ((JD p D : ℕ) : ℝ) ≤ Real.exp (2 * p + (p + 1) * D) := by
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have e1 : 2 * (p:ℝ) ≤ Real.exp (2 * p) := self_le_exp _
  have e2 : (D:ℝ)^p ≤ Real.exp ((p:ℝ) * D) := by
    calc (D:ℝ)^p ≤ (Real.exp D)^p := by
          exact pow_le_pow_left₀ hD (self_le_exp _) p
      _ = Real.exp ((p:ℝ) * D) := by rw [← Real.exp_nat_mul]
  have e3 : (2:ℝ)^D ≤ Real.exp D := by
    calc (2:ℝ)^D ≤ (Real.exp 1)^D := by
          refine pow_le_pow_left₀ (by norm_num) ?_ D
          linarith [Real.add_one_le_exp (1:ℝ)]
      _ = Real.exp D := by rw [← Real.exp_nat_mul, mul_one]
  have hrw : 2 * ((JD p D : ℕ) : ℝ) = (2 * (p:ℝ)) * ((D:ℝ)^p) * ((2:ℝ)^D) := by
    unfold JD; push_cast; ring
  rw [hrw]
  calc (2 * (p:ℝ)) * ((D:ℝ)^p) * ((2:ℝ)^D)
      ≤ Real.exp (2 * p) * Real.exp ((p:ℝ) * D) * Real.exp D := by
        gcongr
    _ = Real.exp (2 * p + (p + 1) * D) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-! ## 3.  The derived concentration exponent -/

section Core

variable {p : ℕ} {c : ℝ}

/-- **The derived lower bound on the concentration exponent.**  Once the
exponential factor `2^E` exceeds `192B²/A` (with `A = κ θ_min²/16`) the pinned
margin dominates the wobble budget:

* `48 B²/k_D < γ_D`  (so the grid hypothesis of Target 4 holds, and `γ_D > 0`);
* `k_D γ_D² / (1152 B⁴) ≥ A²/(4608 B⁴) · 2^E`.

Nothing here is assumed: `Δ_D` comes from Target 3 and `k_D` from the exactly
balanced design. -/
lemma concentration_exponent_ge (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) ≤ p)
    (M : ℕ) (κ tmin B : ℝ) (hA : 0 < κ * tmin / 16) (hB : 0 < B)
    (hbig : 192 * B ^ 2 / (κ * tmin / 16) ≤ (2:ℝ) ^ (expOf p c M)) :
    48 * B ^ 2 / kD p M (depthOf p c M) < gammaD p M (depthOf p c M) κ tmin B
    ∧ (κ * tmin / 16) ^ 2 / (4608 * B ^ 4) * (2:ℝ) ^ (expOf p c M)
      ≤ kD p M (depthOf p c M)
          * (gammaD p M (depthOf p c M) κ tmin B) ^ 2 / (1152 * B ^ 4) := by
  set D := depthOf p c M with hD
  set r := D / p with hr
  set E := expOf p c M with hE
  set n1 := p * M - D with hn1
  set A : ℝ := κ * tmin / 16 with hAdef
  have hEr : E + 4 * r = n1 := expOf_add hp hc hcp M
  have hn1pos : (0:ℝ) < 2 ^ n1 := by positivity
  have h2r : (1:ℝ) ≤ 2 ^ (2 * r) := one_le_pow₀ (by norm_num)
  have hqpos : (0:ℝ) < (1/4:ℝ) ^ r := by positivity
  have hEpos : (0:ℝ) < 2 ^ E := by positivity
  have hAE : 192 * B ^ 2 ≤ A * 2 ^ E := by
    rw [div_le_iff₀ hA] at hbig; nlinarith [hbig]
  have hsplit2 := pow_split_two n1 r E hEr
  have hsplit4 := pow_split_four n1 r E hEr
  have hpart1 : 48 * B ^ 2 / (2:ℝ) ^ n1 ≤ (A * (1/4:ℝ) ^ r) / 4 := by
    rw [div_le_iff₀ hn1pos]
    have hrw : (A * (1/4:ℝ) ^ r) / 4 * 2 ^ n1 = A / 4 * (2 ^ n1 * (1/4:ℝ) ^ r) := by ring
    rw [hrw, hsplit2]
    nlinarith [hAE, h2r, hA.le, hEpos]
  have hkD : kD p M D = (2:ℝ) ^ n1 := rfl
  have hdel : deltaD p κ tmin D = A * (1/4:ℝ) ^ r := rfl
  have hDpos : (0:ℝ) < A * (1/4:ℝ) ^ r := by positivity
  have hgam : (A * (1/4:ℝ) ^ r) / 2 ≤ gammaD p M D κ tmin B := by
    unfold gammaD
    rw [hdel, hkD]
    linarith [hpart1]
  have hgrid : 48 * B ^ 2 / kD p M D < gammaD p M D κ tmin B := by
    rw [hkD]
    linarith [hpart1, hgam]
  have hgam0 : (0:ℝ) < (A * (1/4:ℝ) ^ r) / 2 := by positivity
  refine ⟨hgrid, ?_⟩
  have hsq : ((A * (1/4:ℝ) ^ r) / 2) ^ 2 ≤ (gammaD p M D κ tmin B) ^ 2 := by
    nlinarith [hgam, hgam0]
  have hkey : A ^ 2 / 4 * 2 ^ E ≤ kD p M D * (gammaD p M D κ tmin B) ^ 2 := by
    rw [hkD]
    have hid : (2:ℝ) ^ n1 * ((A * (1/4:ℝ) ^ r) / 2) ^ 2 = A ^ 2 / 4 * 2 ^ E := by
      have : ((A * (1/4:ℝ) ^ r) / 2) ^ 2 = A ^ 2 / 4 * ((1/4:ℝ) ^ r) ^ 2 := by ring
      rw [this, ← mul_assoc, mul_comm ((2:ℝ) ^ n1) (A ^ 2 / 4), mul_assoc, hsplit4]
    calc A ^ 2 / 4 * 2 ^ E = (2:ℝ) ^ n1 * ((A * (1/4:ℝ) ^ r) / 2) ^ 2 := hid.symm
      _ ≤ (2:ℝ) ^ n1 * (gammaD p M D κ tmin B) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hn1pos)
  have hden : (0:ℝ) < 1152 * B ^ 4 := by positivity
  calc A ^ 2 / (4608 * B ^ 4) * 2 ^ E
      = (A ^ 2 / 4 * 2 ^ E) / (1152 * B ^ 4) := by field_simp; ring
    _ ≤ kD p M D * (gammaD p M D κ tmin B) ^ 2 / (1152 * B ^ 4) := by
        gcongr

end Core

/-! ## 4.  Items 1–7 of Target 5 -/

section Items

variable {p : ℕ} {c : ℝ}

/-- A `ℕ`-valued function with a linear lower bound diverges. -/
lemma tendsto_nat_of_linear_lb {f : ℕ → ℕ} {beta : ℝ} (hbeta : 0 < beta)
    (h : ∀ M : ℕ, beta * M ≤ (f M : ℝ)) : Tendsto f atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((b : ℝ) / beta + 1)
  refine ⟨N, fun M hM => ?_⟩
  have hMN : (N:ℝ) ≤ M := Nat.cast_le.mpr hM
  have h1 : (b : ℝ) / beta + 1 ≤ (M:ℝ) := le_trans hN hMN
  have h2 : (b : ℝ) ≤ beta * M := by
    rw [div_add' _ _ _ (ne_of_gt hbeta), div_le_iff₀ hbeta] at h1
    nlinarith [h1]
  exact_mod_cast le_trans h2 (h M)

/-- **Item 6 (exponent divergence), geometric core.**  `E(M) → ∞` exactly when
`c (p+4) < p`. -/
theorem tendsto_expOf_atTop (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p) :
    Tendsto (fun M : ℕ => expOf p c M) atTop atTop :=
  tendsto_nat_of_linear_lb (by linarith) (fun M => expOf_ge hp hc hcp.le M)

theorem tendsto_two_pow_expOf (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p) :
    Tendsto (fun M : ℕ => (2:ℝ) ^ (expOf p c M)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_expOf_atTop hp hc hcp)

/-- **Item 2.**  `k_n = n/2^{D_n} → ∞`. -/
theorem tendsto_kD_atTop (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p) :
    Tendsto (fun M : ℕ => kD p M (depthOf p c M)) atTop atTop := by
  refine tendsto_atTop_mono (fun M => ?_) (tendsto_two_pow_expOf hp hc hcp)
  have h := expOf_add hp hc hcp.le M
  have hle : expOf p c M ≤ p * M - depthOf p c M := by omega
  exact pow_le_pow_right₀ (by norm_num) hle

/-- **Item 3.**  The population-tree cell diameter tends to `0` along the depth
schedule; this is derived from the greedy balancing theorem of Target 2. -/
theorem tendsto_cellDiameter_zero (hp : 0 < p) (hc : 0 < c) (C : ℕ) :
    Tendsto (fun M : ℕ => cellDiameterBound p C (depthOf p c M)) atTop (𝓝 0) :=
  (tendsto_cellDiameterBound_atTop_zero p C hp).comp (tendsto_depthOf_atTop hp hc)

/-- The exponential factor eventually dominates any constant. -/
lemma eventually_two_pow_expOf_ge (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p) (a : ℝ) :
    ∀ᶠ M : ℕ in atTop, a ≤ (2:ℝ) ^ (expOf p c M) :=
  (tendsto_two_pow_expOf hp hc hcp).eventually_ge_atTop a

/-- **Item 4.**  The pinned margin is eventually positive — indeed the strict
grid condition `48B²/k_D < γ_D` of Target 4 eventually holds. -/
theorem eventually_gammaD_pos (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p)
    (κ tmin B : ℝ) (hA : 0 < κ * tmin / 16) (hB : 0 < B) :
    ∀ᶠ M : ℕ in atTop,
      48 * B ^ 2 / kD p M (depthOf p c M) < gammaD p M (depthOf p c M) κ tmin B
      ∧ 0 < gammaD p M (depthOf p c M) κ tmin B := by
  filter_upwards [eventually_two_pow_expOf_ge hp hc hcp (192 * B ^ 2 / (κ * tmin / 16))]
    with M hM
  have h := (concentration_exponent_ge hp hc hcp.le M κ tmin B hA hB hM).1
  refine ⟨h, lt_of_le_of_lt ?_ h⟩
  have : (0:ℝ) < kD p M (depthOf p c M) := by unfold kD; positivity
  positivity

/-- The concentration exponent of Target 4. -/
noncomputable def concExp (p : ℕ) (c : ℝ) (M : ℕ) (κ tmin B : ℝ) : ℝ :=
  kD p M (depthOf p c M) * (gammaD p M (depthOf p c M) κ tmin B) ^ 2 / (1152 * B ^ 4)

/-- **Item 6.**  `k_n γ_n²/B⁴ − log J_n → ∞`; the divergence of the exponent
itself is the substance, and `log J_n = O(D_n) = O(M)` is dominated by
`2^{E(M)}`. -/
theorem tendsto_concExp_atTop (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p)
    (κ tmin B : ℝ) (hA : 0 < κ * tmin / 16) (hB : 0 < B) :
    Tendsto (fun M : ℕ => concExp p c M κ tmin B) atTop atTop := by
  have hcz : (0:ℝ) < (κ * tmin / 16) ^ 2 / (4608 * B ^ 4) := by positivity
  have hbase : Tendsto
      (fun M : ℕ => (κ * tmin / 16) ^ 2 / (4608 * B ^ 4) * (2:ℝ) ^ (expOf p c M))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcz (tendsto_two_pow_expOf hp hc hcp)
  refine tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [eventually_two_pow_expOf_ge hp hc hcp (192 * B ^ 2 / (κ * tmin / 16))]
    with M hM
  exact (concentration_exponent_ge hp hc hcp.le M κ tmin B hA hB hM).2

/-- The right-hand side of the Target-4 bound. -/
noncomputable def hsbvBound (p : ℕ) (c : ℝ) (M : ℕ) (κ tmin B : ℝ) : ℝ :=
  4 * (2 * ((JD p (depthOf p c M) : ℕ) : ℝ)
    * Real.exp (-(kD p M (depthOf p c M)
        * (gammaD p M (depthOf p c M) κ tmin B) ^ 2) / (1152 * B ^ 4))) ^ 2

/-- **Item 7.**  The Target-4 bound tends to `0`.  The union-bound cardinality
contributes `exp(O(M))` while the exponent grows like `2^{E(M)} ≥ E(M)²`, which
is quadratic in `M`; hence the exponential wins. -/
theorem tendsto_hsbvBound_zero (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p)
    (κ tmin B : ℝ) (hA : 0 < κ * tmin / 16) (hB : 0 < B) :
    Tendsto (fun M : ℕ => hsbvBound p c M κ tmin B) atTop (𝓝 0) := by
  set beta : ℝ := (p : ℝ) - c * (p + 4) with hbeta
  have hbeta0 : 0 < beta := by rw [hbeta]; linarith
  set c0 : ℝ := (κ * tmin / 16) ^ 2 / (4608 * B ^ 4) with hc0def
  have hc0 : 0 < c0 := by rw [hc0def]; positivity
  set g : ℕ → ℝ := fun M => 2 * (p:ℝ) + ((p:ℝ) + 1) * ((p:ℝ) * M) - c0 * beta ^ 2 * (M:ℝ) ^ 2
    with hgdef
  have hglim : Tendsto (fun M : ℕ => 4 * Real.exp (g M) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto g atTop atBot := by
      have := tendsto_quadratic_atBot (2 * (p:ℝ)) (((p:ℝ) + 1) * (p:ℝ)) (c0 * beta ^ 2)
        (by positivity)
      refine this.congr fun M => ?_
      rw [hgdef]; ring
    have h2 : Tendsto (fun M : ℕ => Real.exp (g M)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 := (h2.pow 2).const_mul (4:ℝ)
    simpa using h3
  refine squeeze_zero' (Eventually.of_forall fun M => by unfold hsbvBound; positivity) ?_ hglim
  filter_upwards [eventually_two_pow_expOf_ge hp hc hcp (192 * B ^ 2 / (κ * tmin / 16)),
    (tendsto_expOf_atTop hp hc hcp).eventually_ge_atTop 4] with M hM hM4
  set D := depthOf p c M with hDdef
  set E := expOf p c M with hEdef
  -- the exponent
  have hconc := (concentration_exponent_ge hp hc hcp.le M κ tmin B hA hB hM).2
  set t : ℝ := kD p M D * (gammaD p M D κ tmin B) ^ 2 / (1152 * B ^ 4) with htdef
  have ht0 : 0 ≤ t := by
    rw [htdef]
    have : (0:ℝ) < kD p M D := by unfold kD; positivity
    positivity
  -- 2^E ≥ E² ≥ (beta M)²
  have hEsq : ((E:ℝ)) ^ 2 ≤ (2:ℝ) ^ E := by
    have := sq_le_two_pow E hM4
    exact_mod_cast this
  have hEge : beta * M ≤ (E : ℝ) := expOf_ge hp hc hcp.le M
  have hbM : 0 ≤ beta * (M:ℝ) := by positivity
  have hquad : (beta * (M:ℝ)) ^ 2 ≤ ((E:ℝ)) ^ 2 := by nlinarith [hEge, hbM]
  have htge : c0 * beta ^ 2 * (M:ℝ) ^ 2 ≤ t := by
    have h1 : c0 * (beta * (M:ℝ)) ^ 2 ≤ c0 * (2:ℝ) ^ E :=
      mul_le_mul_of_nonneg_left (le_trans hquad hEsq) hc0.le
    have h2 : c0 * beta ^ 2 * (M:ℝ) ^ 2 = c0 * (beta * (M:ℝ)) ^ 2 := by ring
    rw [h2]
    exact le_trans h1 hconc
  -- the cardinality
  have hJ := two_JD_le_exp p D
  have hDle : (D:ℝ) ≤ (p:ℝ) * M := by
    have := depthOf_le_pM hp hc hcp.le M
    have h' : (D:ℝ) ≤ ((p * M : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; exact h'
  have hexpo : 2 * (p:ℝ) + ((p:ℝ) + 1) * D - t ≤ g M := by
    rw [hgdef]
    have hp1 : (0:ℝ) ≤ (p:ℝ) + 1 := by positivity
    nlinarith [hDle, htge, hp1]
  -- assemble
  have hexpnn : (0:ℝ) ≤ Real.exp (-(kD p M D * (gammaD p M D κ tmin B) ^ 2) / (1152 * B ^ 4)) :=
    (Real.exp_pos _).le
  have hrw : (-(kD p M D * (gammaD p M D κ tmin B) ^ 2) / (1152 * B ^ 4)) = -t := by
    rw [htdef]; ring
  have hstep : 2 * ((JD p D : ℕ) : ℝ) * Real.exp (-t) ≤ Real.exp (g M) := by
    calc 2 * ((JD p D : ℕ) : ℝ) * Real.exp (-t)
        ≤ Real.exp (2 * (p:ℝ) + ((p:ℝ) + 1) * D) * Real.exp (-t) := by
          gcongr
      _ = Real.exp (2 * (p:ℝ) + ((p:ℝ) + 1) * D - t) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (g M) := Real.exp_le_exp.2 hexpo
  have hnn : 0 ≤ 2 * ((JD p D : ℕ) : ℝ) * Real.exp (-t) := by positivity
  unfold hsbvBound
  rw [← hDdef, hrw]
  gcongr 4 * ?_
  exact pow_le_pow_left₀ hnn hstep 2

/-! ## 5.  The learned tree: `H_SBV → 0` -/

/-- The design resolution must support the depth: `D_n ≤ M` holds as soon as
`c p ≤ 1`.  This is a property of the finite balanced design (`n = 2^{pM}`
points, `M` dyadic levels per coordinate), not of the statistical argument. -/
lemma depthOf_le_M (hcp1 : c * p ≤ 1) (M : ℕ) : depthOf p c M ≤ M := by
  unfold depthOf
  have hM : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
  have h : c * ((p * M : ℕ) : ℝ) ≤ (M:ℝ) := by push_cast; nlinarith
  calc ⌊c * ((p * M : ℕ) : ℝ)⌋₊ ≤ ⌊(M:ℝ)⌋₊ := Nat.floor_le_floor h
    _ = M := by simp

/-- Every positive dyadic resolution has two distinct design points, so the
SBV pair set is nonempty. -/
lemma pairSet_nonempty_of_design [NeZero p] (hp : 0 < p)
    (n : ℕ → ℕ) (e : ∀ M, Fin (n M) ≃ (BitIdx p M → Bool)) (M : ℕ) :
    (pairSet (n (M + 1))).Nonempty := by
  let q : BitIdx p (M + 1) := (⟨0, hp⟩, ⟨0, Nat.succ_pos M⟩)
  let z : BitIdx p (M + 1) → Bool := fun _ => false
  let o : BitIdx p (M + 1) → Bool := fun _ => true
  let i : Fin (n (M + 1)) := (e (M + 1)).symm z
  let j : Fin (n (M + 1)) := (e (M + 1)).symm o
  have hij : i ≠ j := by
    intro h
    have h' := congrArg (e (M + 1)) h
    have hzo : z = o := by simpa [i, j] using h'
    have hfalse := congrFun hzo q
    simp [z, o] at hfalse
  exact ⟨(i, j), by simp [pairSet, hij]⟩

/-- **TARGET 5, item 7.**  The exact SBV H2.1 quantity of the recursively grown,
genuinely response-dependent midpoint CART tends to `0` along the depth schedule
`D_n = ⌊c log₂ n⌋`. -/
theorem recursive_cart_hsbv_tendsto_zero [NeZero p]
    (hp : 0 < p) (hc : 0 < c) (hcp : c * (p + 4) < p) (hcp1 : c * p ≤ 1)
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (hB : 0 < B) (hκ : 0 ≤ κ)
    (htmin : ∀ j, tmin ≤ θ j ^ 2) (hA : 0 < κ * tmin / 16)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (n : ℕ → ℕ) (e : ∀ M, Fin (n M) ≃ (BitIdx p M → Bool))
    (hobs : ∀ M (y : Fin (n M) → Bool) (i : Fin (n M)), |obsVal θ M σ (e M) y i| ≤ B) :
    Tendsto (fun M : ℕ =>
        exactSbvH2 (fun _ : Unit => (1:ℝ)) (fun _ : Unit => rademacherLaw (n (M + 1)))
          (connCoord (uniformX p (M + 1) (n (M + 1)))
            (cartLeaf θ (M + 1) σ (depthOf p c (M + 1)) (e (M + 1)))
            (fun _ i => (e (M + 1)) i))
          (connCoord (uniformX p (M + 1) (n (M + 1)))
            (cartLeaf θ (M + 1) σ (depthOf p c (M + 1)) (e (M + 1)))
            (fun _ i => (e (M + 1)) i)) (pairSet_nonempty_of_design hp n e M))
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun M : ℕ => hsbvBound p c (M + 1) κ tmin B) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_hsbvBound_zero hp hc.le hcp κ tmin B hA hB)
  have hmargin : ∀ᶠ M : ℕ in atTop,
      48 * B ^ 2 / kD p (M + 1) (depthOf p c (M + 1))
        < gammaD p (M + 1) (depthOf p c (M + 1)) κ tmin B :=
    ((tendsto_add_atTop_nat 1).eventually
      (eventually_gammaD_pos hp hc.le hcp κ tmin B hA hB)).mono
        (fun _ h => h.1)
  refine squeeze_zero' (Eventually.of_forall fun M => by
      unfold exactSbvH2; positivity) ?_
    hbound
  filter_upwards [hmargin] with M hM
  exact recursive_midpoint_cart_sbvH2_bound θ σ B κ tmin (e (M + 1))
    (depthOf_le_M hcp1 (M + 1)) hB (hobs (M + 1)) hκ htmin hnr hties
      (pairSet_nonempty_of_design hp n e M) hM

end Items

end BRTC.CART.RML
