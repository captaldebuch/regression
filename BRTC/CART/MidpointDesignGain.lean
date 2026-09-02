import BRTC.CART.ProductLawAlgebra
import BRTC.CART.GreedyMidpointBalancing

/-!
# Target 1: the exact population CART gain of a midpoint split

## The design

`X` is uniform on `[0,1]^p`, represented by the *exactly balanced dyadic
design* of resolution `M`: a design point is a bit matrix

  `x : Fin p × Fin M → Bool`,

and the `i`-th covariate of that point is the centre of the corresponding
dyadic interval,

  `designCoord M x i = 2^(-(M+1)) + ∑_{d < M} x (i,d) 2^(-(d+1))`.

The `2^(Mp)` design points are the centres of the `2^(Mp)` dyadic cells of
resolution `M`; the design is exactly balanced, and every dyadic cell reachable
by midpoint splits contains exactly its uniform share of design points.  The
uniform law on a dyadic cell is the product law `cellLaw r o` which pins the
first `r i` bits of coordinate `i` to `o` and puts the fair coin on the
remaining bits.

## The model

`m(x) = ∑ⱼ θⱼ xⱼ` (`regFun`), and `Y = m(X) + ε` with `ε = ±σ` an independent
fair sign (`respFun`).

## The result

`midpoint_population_gain` : the population normalized variance-reduction gain
of the midpoint split of coordinate `j` at a cell whose side length in
coordinate `j` is `ℓⱼ = 2^(-rⱼ)` is **exactly**

  `G_j(A) = θⱼ² ℓⱼ² / 16`.

`midpoint_population_gain_resp` states the same for the response `Y`: the
independent centred noise leaves every population gain unchanged.

Two immediate corollaries (`popGain_update_self`, `popGain_update_other`,
re-exported here as `gain_self_quartered` and `gain_other_unchanged`) say that
splitting coordinate `j` divides its future population score by four and leaves
the other coordinate scores unchanged — which is exactly the primitive
deterministic process analysed in `BRTC.CART.GreedyMidpointBalancing`.
-/

namespace BRTC.CART.RML

open Finset

section Design

variable {p M : ℕ}

/-- The design bit index set: coordinate `i`, dyadic level `d`. -/
abbrev BitIdx (p M : ℕ) := Fin p × Fin M

/-- `0/1` value of a bit. -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma bitVal_true : bitVal true = 1 := rfl
@[simp] lemma bitVal_false : bitVal false = 0 := rfl

/-- The `i`-th covariate of a design point: the centre of a resolution-`M`
dyadic interval. -/
noncomputable def designCoord (M : ℕ) (x : BitIdx p M → Bool) (i : Fin p) : ℝ :=
  (1/2 : ℝ) ^ (M + 1) + ∑ d : Fin M, bitVal (x (i, d)) * (1/2 : ℝ) ^ ((d : ℕ) + 1)

/-- The coefficient attached to the bit `q = (i,d)` in the additive model. -/
noncomputable def bitCoef (θ : Fin p → ℝ) (q : BitIdx p M) : ℝ :=
  θ q.1 * (1/2 : ℝ) ^ ((q.2 : ℕ) + 1)

/-- The regression function `m(x) = ∑ⱼ θⱼ xⱼ`, written as an affine function of
the design bits. -/
noncomputable def regFun (θ : Fin p → ℝ) (M : ℕ) (x : BitIdx p M → Bool) : ℝ :=
  (∑ i, θ i) * (1/2 : ℝ) ^ (M + 1) + ∑ q : BitIdx p M, bitCoef θ q * bitVal (x q)

/-- Faithfulness of the bit representation: `regFun` really is `∑ⱼ θⱼ xⱼ`. -/
theorem regFun_eq_linear (θ : Fin p → ℝ) (M : ℕ) (x : BitIdx p M → Bool) :
    regFun θ M x = ∑ i, θ i * designCoord M x i := by
  unfold regFun designCoord bitCoef
  rw [Finset.sum_congr rfl (fun i _ => by
        rw [mul_add] : ∀ i ∈ (univ : Finset (Fin p)), θ i * ((1/2:ℝ)^(M+1)
          + ∑ d : Fin M, bitVal (x (i, d)) * (1/2:ℝ)^((d:ℕ)+1))
        = θ i * (1/2:ℝ)^(M+1)
          + θ i * ∑ d : Fin M, bitVal (x (i, d)) * (1/2:ℝ)^((d:ℕ)+1))]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

end Design

section CellLaw

variable {p M : ℕ}

/-- The uniform law on the dyadic cell with `r i` pinned bits in coordinate
`i`, the pinned values being those of the reference point `o`. -/
noncomputable def cellLaw (r : Fin p → ℕ) (o : BitIdx p M → Bool) :
    BitIdx p M → Bool → ℝ :=
  fun q b => if (q.2 : ℕ) < r q.1 then (if b = o q then 1 else 0) else 1/2

lemma cellLaw_total (r : Fin p → ℕ) (o : BitIdx p M → Bool) (q : BitIdx p M) :
    ∑ b : Bool, cellLaw r o q b = 1 := by
  unfold cellLaw
  by_cases h : (q.2 : ℕ) < r q.1 <;> simp [h]

lemma cellLaw_nonneg (r : Fin p → ℕ) (o : BitIdx p M → Bool) (q : BitIdx p M) (b : Bool) :
    0 ≤ cellLaw r o q b := by
  unfold cellLaw
  split
  · split <;> norm_num
  · norm_num

/-- The mean of the bit `q` under the uniform law on the cell. -/
lemma cellLaw_bitMean (r : Fin p → ℕ) (o : BitIdx p M → Bool) (q : BitIdx p M) :
    ∑ b : Bool, cellLaw r o q b * bitVal b
      = if (q.2 : ℕ) < r q.1 then bitVal (o q) else 1/2 := by
  unfold cellLaw
  by_cases h : (q.2 : ℕ) < r q.1
  · simp only [h, if_true]
    cases hb : o q <;> simp [bitVal]
  · simp only [h, if_false]
    simp [bitVal]

/-- The population mean of the regression function on a dyadic cell. -/
noncomputable def cellMean (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) : ℝ :=
  prodExp (cellLaw r o) (regFun θ M)

/-- Exact formula for the cell mean: it is `m` evaluated at the cell centre. -/
theorem cellMean_eq (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ) (o : BitIdx p M → Bool) :
    cellMean θ M r o = (∑ i, θ i) * (1/2 : ℝ) ^ (M + 1)
      + ∑ q : BitIdx p M, bitCoef θ q * (if (q.2 : ℕ) < r q.1 then bitVal (o q) else 1/2) := by
  unfold cellMean regFun
  rw [prodExp_add (cellLaw r o) (fun _ => (∑ i, θ i) * (1/2 : ℝ) ^ (M + 1))
      (fun x => ∑ q : BitIdx p M, bitCoef θ q * bitVal (x q))]
  rw [prodExp_const _ (cellLaw_total r o) _]
  congr 1
  rw [prodExp_linear (cellLaw r o) (cellLaw_total r o) (bitCoef θ) (fun _ b => bitVal b)]
  exact Finset.sum_congr rfl fun q _ => by rw [cellLaw_bitMean]

end CellLaw

section Gain

variable {p M : ℕ}

/-- The left child of the midpoint split of coordinate `j`: one more pinned bit
in coordinate `j`, pinned to `false`. -/
noncomputable def childLaw (r : Fin p → ℕ) (o : BitIdx p M → Bool) (j : Fin p)
    (hj : r j < M) (side : Bool) : BitIdx p M → Bool → ℝ :=
  cellLaw (Function.update r j (r j + 1)) (Function.update o (j, (⟨r j, hj⟩ : Fin M)) side)

/-- Mean of `m` on the child cell. -/
noncomputable def childMean (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) (j : Fin p) (hj : r j < M) (side : Bool) : ℝ :=
  cellMean θ M (Function.update r j (r j + 1))
    (Function.update o (j, (⟨r j, hj⟩ : Fin M)) side)

/-- **The exact child mean gap.**  The midpoint split of coordinate `j` at a
cell with side length `ℓⱼ = 2^(-rⱼ)` separates the two child means of `m` by
exactly `θⱼ ℓⱼ / 2`. -/
theorem childMean_gap (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ) (o : BitIdx p M → Bool)
    (j : Fin p) (hj : r j < M) :
    childMean θ M r o j hj false - childMean θ M r o j hj true
      = - (θ j * (1/2 : ℝ) ^ (r j) / 2) := by
  classical
  set q₀ : BitIdx p M := (j, (⟨r j, hj⟩ : Fin M)) with hq₀
  set r' := Function.update r j (r j + 1) with hr'
  unfold childMean
  rw [cellMean_eq, cellMean_eq, ← hr']
  have hsub : ∀ q : BitIdx p M,
      bitCoef θ q * (if (q.2 : ℕ) < r' q.1 then
          bitVal (Function.update o q₀ false q) else 1/2)
        - bitCoef θ q * (if (q.2 : ℕ) < r' q.1 then
          bitVal (Function.update o q₀ true q) else 1/2)
        = if q = q₀ then - bitCoef θ q₀ else 0 := by
    intro q
    by_cases hq : q = q₀
    · have hlt : ((q₀.2 : ℕ)) < r' q₀.1 := by
        rw [hr', hq₀]; simp
      rw [hq, Function.update_self, Function.update_self]
      simp [hlt]
    · have hne : Function.update o q₀ false q = o q := Function.update_of_ne hq _ _
      have hne' : Function.update o q₀ true q = o q := Function.update_of_ne hq _ _
      rw [hne, hne', if_neg hq]
      ring
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun q _ => hsub q), Finset.sum_ite_eq' univ q₀
      (fun _ => - bitCoef θ q₀)]
  simp only [Finset.mem_univ, if_true]
  unfold bitCoef
  rw [hq₀]
  simp only
  rw [pow_succ]
  ring

/-- The population normalized variance-reduction gain of the midpoint split of
coordinate `j` at the dyadic cell `(r, o)`.  Both children carry exactly half
of the cell's mass, so the normalization factor is `p_L p_R = 1/4`. -/
noncomputable def designGain (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) (j : Fin p) (hj : r j < M) : ℝ :=
  (1/4 : ℝ) * (childMean θ M r o j hj false - childMean θ M r o j hj true) ^ 2

/-- **TARGET 1.**  The population normalized CART gain of the midpoint split of
coordinate `j` at a rectangle `A` with side length `ℓⱼ(A) = 2^(-rⱼ)` in
coordinate `j` is exactly `θⱼ² ℓⱼ(A)² / 16`.

This is an identity, not a bound. -/
theorem midpoint_population_gain (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) (j : Fin p) (hj : r j < M) :
    designGain θ M r o j hj = θ j ^ 2 * ((1/2 : ℝ) ^ (r j)) ^ 2 / 16 := by
  unfold designGain
  rw [childMean_gap]
  ring

/-- The same gain expressed through the `4^(-r)` score used by the greedy
geometry module: `G_j = popGain θ r j`. -/
theorem midpoint_population_gain_eq_popGain (θ : Fin p → ℝ) (M : ℕ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) (j : Fin p) (hj : r j < M) :
    designGain θ M r o j hj = popGain θ r j := by
  rw [midpoint_population_gain]
  unfold popGain popScore
  congr 2
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Consequence.**  Splitting coordinate `j` divides its future population
score by four. -/
theorem gain_self_quartered (θ : Fin p → ℝ) (r : Fin p → ℕ) (j : Fin p) :
    popGain θ (Function.update r j (r j + 1)) j = popGain θ r j / 4 :=
  popGain_update_self θ r j

/-- **Consequence.**  Splitting coordinate `j` leaves the population score of
every other coordinate unchanged. -/
theorem gain_other_unchanged (θ : Fin p → ℝ) (r : Fin p → ℕ) {i j : Fin p} (h : i ≠ j) :
    popGain θ (Function.update r j (r j + 1)) i = popGain θ r i :=
  popGain_update_other θ r h

end Gain

section Noise

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Expectation on the product of the design law and an independent noise law. -/
noncomputable def jointExp (w : ι → α → ℝ) (v : Bool → ℝ)
    (F : (ι → α) → Bool → ℝ) : ℝ :=
  ∑ x : ι → α, ∑ e : Bool, (∏ i, w i (x i)) * v e * F x e

/-- An independent additive noise contributes only its own mean. -/
theorem jointExp_add (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (v : Bool → ℝ) (hv : ∑ e : Bool, v e = 1)
    (f : (ι → α) → ℝ) (h : Bool → ℝ) :
    jointExp w v (fun x e => f x + h e) = prodExp w f + ∑ e : Bool, v e * h e := by
  classical
  have hmass : ∑ x : ι → α, (∏ i, w i (x i)) = 1 := by
    have := prodExp_const w hw 1
    simpa [prodExp] using this
  unfold jointExp prodExp
  calc ∑ x : ι → α, ∑ e : Bool, (∏ i, w i (x i)) * v e * (f x + h e)
      = ∑ x : ι → α, ((∏ i, w i (x i)) * f x * (∑ e : Bool, v e)
          + (∏ i, w i (x i)) * (∑ e : Bool, v e * h e)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ x : ι → α, ((∏ i, w i (x i)) * f x + (∏ i, w i (x i)) * (∑ e : Bool, v e * h e)) := by
        rw [hv]; simp
    _ = (∑ x : ι → α, (∏ i, w i (x i)) * f x)
          + (∑ x : ι → α, (∏ i, w i (x i))) * (∑ e : Bool, v e * h e) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by rw [hmass, one_mul]

end Noise

section ResponseGain

variable {p M : ℕ}

/-- The fair sign law of the Rademacher noise. -/
noncomputable def signLaw : Bool → ℝ := fun _ => 1/2

/-- The Rademacher noise `ε = ±σ`. -/
noncomputable def noiseVal (σ : ℝ) (e : Bool) : ℝ := if e then σ else -σ

lemma signLaw_total : ∑ e : Bool, signLaw e = 1 := by
  simp [signLaw]

lemma noise_mean_zero (σ : ℝ) : ∑ e : Bool, signLaw e * noiseVal σ e = 0 := by
  simp [signLaw, noiseVal]

/-- The population mean of the *response* `Y = m(X) + ε` on a dyadic cell. -/
noncomputable def cellRespMean (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) : ℝ :=
  jointExp (cellLaw r o) signLaw (fun x e => regFun θ M x + noiseVal σ e)

/-- The independent centred noise does not change the conditional mean. -/
theorem cellRespMean_eq_cellMean (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) :
    cellRespMean θ M σ r o = cellMean θ M r o := by
  unfold cellRespMean cellMean
  rw [jointExp_add _ (cellLaw_total r o) _ signLaw_total, noise_mean_zero, add_zero]

/-- **TARGET 1 for the response.**  The population normalized CART gain
computed from the *responses* `Y = m(X) + ε`, with `ε` an independent fair
`±σ` sign, is the same exact quantity `θⱼ² ℓⱼ²/16`. -/
theorem midpoint_population_gain_resp (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (r : Fin p → ℕ)
    (o : BitIdx p M → Bool) (j : Fin p) (hj : r j < M) :
    (1/4 : ℝ) * (cellRespMean θ M σ (Function.update r j (r j + 1))
          (Function.update o (j, (⟨r j, hj⟩ : Fin M)) false)
        - cellRespMean θ M σ (Function.update r j (r j + 1))
          (Function.update o (j, (⟨r j, hj⟩ : Fin M)) true)) ^ 2
      = θ j ^ 2 * ((1/2 : ℝ) ^ (r j)) ^ 2 / 16 := by
  rw [cellRespMean_eq_cellMean, cellRespMean_eq_cellMean]
  exact midpoint_population_gain θ M r o j hj

end ResponseGain

end BRTC.CART.RML
