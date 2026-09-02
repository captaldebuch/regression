import Mathlib

/-!
# A finite-product-space bounded-differences (McDiarmid) inequality

This module proves, from scratch and with no probabilistic axiom, the
concentration inequality that the finite-grid CART argument needs:

If `A` is a finite alphabet, `p i` are probability weights on `A`
(`i : Fin N`), `W = ∏ i, p i (y i)` is the product law on `Fin N → A`, and
`f : (Fin N → A) → ℝ` changes by at most `c i` when the `i`-th coordinate is
changed, then for every `t ≥ 0` and every `V₀ > 0` with `∑ i, (c i)^2 ≤ V₀`

  `W {y : f y ≥ E f + t} ≤ exp (-t^2 / (2 V₀))`,
  `W {y : |f y - E f| ≥ t} ≤ 2 exp (-t^2 / (2 V₀))`.

The proof is the classical Doob-martingale/Chernoff argument, carried out
entirely with finite sums:

* `exp_mean_zero_bounded_le` — the exponential-moment (Hoeffding-type) bound
  `E e^{λ Z} ≤ e^{λ² c² / 2}` for a mean-zero variable with `|Z| ≤ c`, proved
  from convexity of `exp` and `Real.cosh_le_exp_half_sq`.  (The sharper
  Hoeffding lemma would give `e^{λ² c² / 8}` for a variable whose *range* has
  length `c`; we only use the elementary constant `1/2`, and every constant
  quoted downstream is the one this proof yields.)
* `mgf_le` — the bounded-differences MGF bound
  `E e^{λ (f - E f)} ≤ e^{λ² (∑ c_i²)/2}`, by induction on the number of
  coordinates.
* `measure_upper_tail_le`, `measure_two_sided_tail_le` — Chernoff.

Nothing here is specific to CART; the module is stated for an arbitrary finite
alphabet and an arbitrary finite product law.
-/

namespace BRTC.CART.FiniteMcDiarmid

open Finset

variable {A : Type*} [Fintype A] {N : ℕ}

/-! ## The finite product law -/

/-- The product weight `∏ i, p i (y i)` of a configuration `y`. -/
noncomputable def prodWeight (p : Fin N → A → ℝ) (y : Fin N → A) : ℝ := ∏ i, p i (y i)

/-- The expectation of `f` under the product law with coordinate laws `p`. -/
noncomputable def pexp (p : Fin N → A → ℝ) (f : (Fin N → A) → ℝ) : ℝ :=
  ∑ y, prodWeight p y * f y

omit [Fintype A] in
lemma prodWeight_nonneg {p : Fin N → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (y : Fin N → A) :
    0 ≤ prodWeight p y := Finset.prod_nonneg fun i _ => hp i (y i)

/-- The product law is a probability law. -/
lemma sum_prodWeight (p : Fin N → A → ℝ) (hp1 : ∀ i, ∑ a, p i a = 1) :
    ∑ y, prodWeight p y = 1 := by
  classical
  have h : (univ : Finset (Fin N → A)) = Fintype.piFinset (fun _ => univ) :=
    (Fintype.piFinset_univ).symm
  simp only [prodWeight]
  rw [h, ← Finset.prod_univ_sum (t := fun _ : Fin N => (univ : Finset A)) (f := fun i a => p i a)]
  exact Finset.prod_eq_one fun i _ => hp1 i

lemma pexp_const (p : Fin N → A → ℝ) (hp1 : ∀ i, ∑ a, p i a = 1) (t : ℝ) :
    pexp p (fun _ => t) = t := by
  rw [pexp, ← Finset.sum_mul, sum_prodWeight p hp1, one_mul]

lemma pexp_sub (p : Fin N → A → ℝ) (F G : (Fin N → A) → ℝ) :
    pexp p (fun y => F y - G y) = pexp p F - pexp p G := by
  simp only [pexp, mul_sub, Finset.sum_sub_distrib]

lemma pexp_smul (p : Fin N → A → ℝ) (t : ℝ) (F : (Fin N → A) → ℝ) :
    pexp p (fun y => t * F y) = t * pexp p F := by
  simp only [pexp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma pexp_mono {p : Fin N → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (F G : (Fin N → A) → ℝ)
    (h : ∀ y, F y ≤ G y) : pexp p F ≤ pexp p G :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (prodWeight_nonneg hp y)

lemma abs_pexp_le {p : Fin N → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (F : (Fin N → A) → ℝ) (K : ℝ) (hF : ∀ y, |F y| ≤ K) : |pexp p F| ≤ K := by
  calc |pexp p F| ≤ ∑ y, |prodWeight p y * F y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, prodWeight p y * K := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (prodWeight_nonneg hp y)]
        exact mul_le_mul_of_nonneg_left (hF y) (prodWeight_nonneg hp y)
    _ = K := by rw [← Finset.sum_mul, sum_prodWeight p hp1, one_mul]

/-- Splitting the product expectation on the first coordinate. -/
lemma pexp_succ (p : Fin (N+1) → A → ℝ) (f : (Fin (N+1) → A) → ℝ) :
    pexp p f = ∑ a, p 0 a * pexp (fun i => p i.succ) (fun z => f (Fin.cons a z)) := by
  classical
  have hEq : ∑ y : Fin (N+1) → A, prodWeight p y * f y
      = ∑ az : A × (Fin N → A), prodWeight p (Fin.cons az.1 az.2) * f (Fin.cons az.1 az.2) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N+1) => A)).symm _ _
      (by intro y; simp [Fin.consEquiv])
  rw [pexp, hEq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hpw : prodWeight p (Fin.cons a z) = p 0 a * prodWeight (fun i => p i.succ) z := by
    simp [prodWeight, Fin.prod_univ_succ]
  rw [hpw]; ring

/-! ## The exponential-moment bound -/

/-- **Hoeffding-type exponential moment bound.**  A mean-zero random variable on
a finite probability space with `|Z| ≤ c` satisfies `E e^{λ Z} ≤ e^{λ² c²/2}`.

Proof: convexity of `exp` on `[-c, c]` gives
`e^{λ z} ≤ ((c-z)/2c) e^{-λc} + ((c+z)/2c) e^{λc}`; taking expectations and using
`E Z = 0` gives `cosh (λ c)`, and `cosh x ≤ e^{x²/2}`. -/
theorem exp_mean_zero_bounded_le (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (Z : A → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ a, |Z a| ≤ c)
    (hmean : ∑ a, q a * Z a = 0) (lam : ℝ) :
    ∑ a, q a * Real.exp (lam * Z a) ≤ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  rcases eq_or_lt_of_le hc0 with hc00 | hcpos
  · have hZ : ∀ a, Z a = 0 := by
      intro a
      have h := hc a
      rw [← hc00] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    simp only [hZ, mul_zero, Real.exp_zero, mul_one, hq1, ← hc00]
    norm_num
  · have key : ∀ a, Real.exp (lam * Z a)
        ≤ ((c - Z a) / (2 * c)) * Real.exp (-(lam * c))
          + ((c + Z a) / (2 * c)) * Real.exp (lam * c) := by
      intro a
      have habs := abs_le.mp (hc a)
      have h1 : 0 ≤ (c - Z a) / (2 * c) := by apply div_nonneg <;> linarith
      have h2 : 0 ≤ (c + Z a) / (2 * c) := by apply div_nonneg <;> linarith
      have hsum : (c - Z a) / (2 * c) + (c + Z a) / (2 * c) = 1 := by field_simp; ring
      have hcx := convexOn_exp.2 (Set.mem_univ (-(lam*c))) (Set.mem_univ (lam*c)) h1 h2 hsum
      simp only [smul_eq_mul] at hcx
      have heq : (c - Z a) / (2 * c) * -(lam * c) + (c + Z a) / (2 * c) * (lam * c)
          = lam * Z a := by field_simp; ring
      rwa [heq] at hcx
    calc ∑ a, q a * Real.exp (lam * Z a)
        ≤ ∑ a, q a * (((c - Z a) / (2 * c)) * Real.exp (-(lam * c))
            + ((c + Z a) / (2 * c)) * Real.exp (lam * c)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (hq a)
      _ = Real.cosh (lam * c) := by
          have expand : ∀ a, q a * (((c - Z a) / (2 * c)) * Real.exp (-(lam * c))
              + ((c + Z a) / (2 * c)) * Real.exp (lam * c))
              = (q a * (1/2) - (q a * Z a) / (2*c)) * Real.exp (-(lam*c))
                + (q a * (1/2) + (q a * Z a) / (2*c)) * Real.exp (lam*c) := by
            intro a; field_simp
          rw [Finset.sum_congr rfl (fun a _ => expand a)]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          have hz : ∑ a, (q a * Z a) / (2*c) = 0 := by
            rw [← Finset.sum_div, hmean]; norm_num
          have s1 : ∑ a, (q a * (1/2) - (q a * Z a) / (2*c)) = 1/2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, hz]; norm_num
          have s2 : ∑ a, (q a * (1/2) + (q a * Z a) / (2*c)) = 1/2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, hz]; norm_num
          rw [s1, s2, Real.cosh_eq]; ring
      _ ≤ Real.exp ((lam * c)^2 / 2) := Real.cosh_le_exp_half_sq _
      _ = Real.exp (lam ^ 2 * c ^ 2 / 2) := by ring_nf

/-! ## The bounded-differences MGF bound -/

/-- **Bounded-differences moment generating function bound.**

If `f` changes by at most `c i` when coordinate `i` is changed, then under the
product law `E e^{λ (f - E f)} ≤ e^{λ² (∑ c_i²)/2}`.  The proof is the
Doob-martingale induction on the number of coordinates, with
`exp_mean_zero_bounded_le` supplying each conditional step. -/
theorem mgf_le : ∀ (N : ℕ) (p : Fin N → A → ℝ) (_hp : ∀ i a, 0 ≤ p i a)
    (_hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin N → A) → ℝ) (c : Fin N → ℝ)
    (_hc0 : ∀ i, 0 ≤ c i)
    (_hbd : ∀ (i : Fin N) (y : Fin N → A) (a : A), |f y - f (Function.update y i a)| ≤ c i)
    (lam : ℝ),
    pexp p (fun y => Real.exp (lam * (f y - pexp p f)))
      ≤ Real.exp (lam ^ 2 * (∑ i, (c i)^2) / 2) := by
  intro N
  induction N with
  | zero =>
      intro p hp hp1 f c hc0 hbd lam
      have hconst : f = fun _ => f (fun i => i.elim0) := by
        funext y
        congr 1
        funext i
        exact i.elim0
      have h1 : pexp p f = f (fun i => i.elim0) := by
        rw [hconst]; exact pexp_const p hp1 _
      rw [h1]
      have : (fun y : Fin 0 → A => Real.exp (lam * (f y - f (fun i => i.elim0))))
          = fun _ => (1:ℝ) := by
        funext y
        rw [hconst]
        simp
      rw [this, pexp_const p hp1]
      simp
  | succ N ih =>
      intro p hp hp1 f c hc0 hbd lam
      classical
      set q := p 0 with hq
      set p' := fun i : Fin N => p i.succ with hp'
      set g : A → (Fin N → A) → ℝ := fun a z => f (Fin.cons a z) with hg
      have hp'nn : ∀ i a, 0 ≤ p' i a := fun i a => hp i.succ a
      have hp'1 : ∀ i, ∑ a, p' i a = 1 := fun i => hp1 i.succ
      -- bounded differences for each slice
      have hgbd : ∀ (a : A) (i : Fin N) (z : Fin N → A) (b : A),
          |g a z - g a (Function.update z i b)| ≤ c i.succ := by
        intro a i z b
        have := hbd i.succ (Fin.cons a z) b
        rwa [← Fin.cons_update] at this
      -- oscillation of the slice means
      have hslice : ∀ (a a' : A) (z : Fin N → A), |g a z - g a' z| ≤ c 0 := by
        intro a a' z
        have h := hbd 0 (Fin.cons a z) a'
        rwa [Fin.update_cons_zero] at h
      set m : A → ℝ := fun a => pexp p' (g a) with hm
      have hmosc : ∀ a a', |m a - m a'| ≤ c 0 := by
        intro a a'
        have : m a - m a' = pexp p' (fun z => g a z - g a' z) := by
          rw [pexp_sub]
        rw [this]
        exact abs_pexp_le hp'nn hp'1 _ _ (fun z => hslice a a' z)
      -- decomposition of the total mean
      have hmean : pexp p f = ∑ a, q a * m a := pexp_succ p f
      set D : A → ℝ := fun a => m a - pexp p f with hD
      have hDmean : ∑ a, q a * D a = 0 := by
        simp only [hD, mul_sub]
        rw [Finset.sum_sub_distrib, ← hmean, ← Finset.sum_mul, hp1 0, one_mul, sub_self]
      have hDbd : ∀ a, |D a| ≤ c 0 := by
        intro a
        have hrep : ∑ a', q a' * (m a - m a') = D a := by
          have hexp : ∑ a', q a' * (m a - m a')
              = (∑ a', q a') * m a - ∑ a', q a' * m a' := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a' _ => by ring
          rw [hexp, hp1 0, one_mul, ← hmean]
        rw [← hrep]
        calc |∑ a', q a' * (m a - m a')| ≤ ∑ a', |q a' * (m a - m a')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a', q a' * c 0 := by
              refine Finset.sum_le_sum fun a' _ => ?_
              rw [abs_mul, abs_of_nonneg (hp 0 a')]
              exact mul_le_mul_of_nonneg_left (hmosc a a') (hp 0 a')
          _ = c 0 := by rw [← Finset.sum_mul, hp1 0, one_mul]
      -- the main computation
      have hstep : ∀ a, pexp p' (fun z => Real.exp (lam * (g a z - pexp p f)))
          = Real.exp (lam * D a) * pexp p' (fun z => Real.exp (lam * (g a z - m a))) := by
        intro a
        rw [← pexp_smul]
        congr 1
        funext z
        rw [← Real.exp_add]
        congr 1
        simp only [hD]
        ring
      have hIH : ∀ a, pexp p' (fun z => Real.exp (lam * (g a z - pexp p' (g a))))
          ≤ Real.exp (lam ^ 2 * (∑ i : Fin N, (c i.succ)^2) / 2) := by
        intro a
        exact ih p' hp'nn hp'1 (g a) (fun i => c i.succ) (fun i => hc0 i.succ) (hgbd a) lam
      have hmain : pexp p (fun y => Real.exp (lam * (f y - pexp p f)))
          = ∑ a, q a * (Real.exp (lam * D a)
              * pexp p' (fun z => Real.exp (lam * (g a z - m a)))) := by
        rw [pexp_succ p (fun y => Real.exp (lam * (f y - pexp p f)))]
        exact Finset.sum_congr rfl fun a _ => by rw [hstep a]
      rw [hmain]
      have hbound : ∑ a, q a * (Real.exp (lam * D a)
            * pexp p' (fun z => Real.exp (lam * (g a z - m a))))
          ≤ ∑ a, q a * (Real.exp (lam * D a) * Real.exp (lam ^ 2 * (∑ i : Fin N, (c i.succ)^2) / 2)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hp 0 a)
        exact mul_le_mul_of_nonneg_left (hIH a) (Real.exp_nonneg _)
      refine hbound.trans ?_
      have hfactor : ∑ a, q a * (Real.exp (lam * D a)
            * Real.exp (lam ^ 2 * (∑ i : Fin N, (c i.succ)^2) / 2))
          = (∑ a, q a * Real.exp (lam * D a)) * Real.exp (lam ^ 2 * (∑ i : Fin N, (c i.succ)^2) / 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor]
      have hhoeff : ∑ a, q a * Real.exp (lam * D a) ≤ Real.exp (lam ^ 2 * (c 0) ^ 2 / 2) :=
        exp_mean_zero_bounded_le q (fun a => hp 0 a) (hp1 0) D (c 0) (hc0 0) hDbd hDmean lam
      calc (∑ a, q a * Real.exp (lam * D a)) * Real.exp (lam ^ 2 * (∑ i : Fin N, (c i.succ)^2) / 2)
          ≤ Real.exp (lam ^ 2 * (c 0) ^ 2 / 2) * Real.exp (lam ^ 2 * (∑ i : Fin N, (c i.succ)^2) / 2) :=
            mul_le_mul_of_nonneg_right hhoeff (Real.exp_nonneg _)
        _ = Real.exp (lam ^ 2 * (∑ i, (c i)^2) / 2) := by
            rw [← Real.exp_add, Fin.sum_univ_succ (f := fun i => (c i)^2)]
            congr 1
            ring

/-! ## Chernoff bounds -/

lemma pexp_neg (p : Fin N → A → ℝ) (f : (Fin N → A) → ℝ) :
    pexp p (fun y => -f y) = -pexp p f := by
  simp only [pexp, mul_neg, Finset.sum_neg_distrib]

/-- **Upper tail of the bounded-differences inequality.**

Under the finite product law, a function with bounded differences `c i` exceeds
its mean by `t` with probability at most `exp (-t² / (2 V₀))`, for any
`V₀ > 0` dominating the variance proxy `∑ (c i)²`.  (`V₀` is kept as a separate
parameter so that the bound is usable when the exact variance proxy is only
known through an upper estimate — including when it vanishes.) -/
theorem measure_upper_tail_le (p : Fin N → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin N → A) → ℝ) (c : Fin N → ℝ)
    (hc0 : ∀ i, 0 ≤ c i)
    (hbd : ∀ (i : Fin N) (y : Fin N → A) (a : A), |f y - f (Function.update y i a)| ≤ c i)
    (V0 : ℝ) (hV0 : 0 < V0) (hcV : ∑ i, (c i)^2 ≤ V0) (t : ℝ) (ht : 0 ≤ t) :
    ∑ y ∈ univ.filter (fun y => pexp p f + t ≤ f y), prodWeight p y
      ≤ Real.exp (-(t^2) / (2 * V0)) := by
  classical
  set lam := t / V0 with hlam
  have hlam0 : 0 ≤ lam := div_nonneg ht hV0.le
  set S := univ.filter (fun y => pexp p f + t ≤ f y) with hS
  have hstep1 : (∑ y ∈ S, prodWeight p y) * Real.exp (lam * t)
      ≤ pexp p (fun y => Real.exp (lam * (f y - pexp p f))) := by
    rw [Finset.sum_mul]
    calc ∑ y ∈ S, prodWeight p y * Real.exp (lam * t)
        ≤ ∑ y ∈ S, prodWeight p y * Real.exp (lam * (f y - pexp p f)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy' : pexp p f + t ≤ f y := by
            rw [hS, Finset.mem_filter] at hy; exact hy.2
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (prodWeight_nonneg hp y)
          exact mul_le_mul_of_nonneg_left (by linarith) hlam0
      _ ≤ ∑ y, prodWeight p y * Real.exp (lam * (f y - pexp p f)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro y _ _
          exact mul_nonneg (prodWeight_nonneg hp y) (Real.exp_nonneg _)
  have hstep2 : pexp p (fun y => Real.exp (lam * (f y - pexp p f)))
      ≤ Real.exp (lam ^ 2 * V0 / 2) := by
    refine (mgf_le N p hp hp1 f c hc0 hbd lam).trans (Real.exp_le_exp.mpr ?_)
    have hl2 : 0 ≤ lam ^ 2 := sq_nonneg lam
    have := mul_le_mul_of_nonneg_left hcV hl2
    linarith
  have hkey : (∑ y ∈ S, prodWeight p y) * Real.exp (lam * t) ≤ Real.exp (lam ^ 2 * V0 / 2) :=
    hstep1.trans hstep2
  have hpos : (0:ℝ) < Real.exp (lam * t) := Real.exp_pos _
  have hfinal : ∑ y ∈ S, prodWeight p y ≤ Real.exp (lam ^ 2 * V0 / 2) / Real.exp (lam * t) :=
    (le_div_iff₀ hpos).mpr hkey
  refine hfinal.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hexact : lam ^ 2 * V0 / 2 - lam * t = -(t^2) / (2 * V0) := by
    rw [hlam]; field_simp; ring
  rw [hexact]

/-- **Two-sided bounded-differences (McDiarmid) inequality**, in the finite
product-space form used by the CART argument. -/
theorem measure_two_sided_tail_le (p : Fin N → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin N → A) → ℝ) (c : Fin N → ℝ)
    (hc0 : ∀ i, 0 ≤ c i)
    (hbd : ∀ (i : Fin N) (y : Fin N → A) (a : A), |f y - f (Function.update y i a)| ≤ c i)
    (V0 : ℝ) (hV0 : 0 < V0) (hcV : ∑ i, (c i)^2 ≤ V0) (t : ℝ) (ht : 0 ≤ t) :
    ∑ y ∈ univ.filter (fun y => t ≤ |f y - pexp p f|), prodWeight p y
      ≤ 2 * Real.exp (-(t^2) / (2 * V0)) := by
  classical
  set S1 := univ.filter (fun y => pexp p f + t ≤ f y) with hS1
  set S2 := univ.filter (fun y => pexp p (fun z => -f z) + t ≤ -f y) with hS2
  have hb1 := measure_upper_tail_le p hp hp1 f c hc0 hbd V0 hV0 hcV t ht
  have hbd' : ∀ (i : Fin N) (y : Fin N → A) (a : A),
      |(fun z => -f z) y - (fun z => -f z) (Function.update y i a)| ≤ c i := by
    intro i y a
    have h := hbd i y a
    calc |(fun z => -f z) y - (fun z => -f z) (Function.update y i a)|
        = |f y - f (Function.update y i a)| := by
          simp only [neg_sub_neg, abs_sub_comm]
      _ ≤ c i := h
  have hb2 := measure_upper_tail_le p hp hp1 (fun z => -f z) c hc0 hbd' V0 hV0 hcV t ht
  have hsub : univ.filter (fun y => t ≤ |f y - pexp p f|) ⊆ S1 ∪ S2 := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases le_abs.mp hy.2 with h | h
    · exact Finset.mem_union_left _ (by rw [hS1, Finset.mem_filter]; exact ⟨mem_univ _, by linarith⟩)
    · refine Finset.mem_union_right _ ?_
      rw [hS2, Finset.mem_filter, pexp_neg]
      exact ⟨mem_univ _, by linarith⟩
  have hnn : ∀ y ∈ (S1 ∪ S2), 0 ≤ prodWeight p y := fun y _ => prodWeight_nonneg hp y
  have hle : ∑ y ∈ univ.filter (fun y => t ≤ |f y - pexp p f|), prodWeight p y
      ≤ ∑ y ∈ S1 ∪ S2, prodWeight p y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro y hy _
    exact prodWeight_nonneg hp y
  have hunion : ∑ y ∈ S1 ∪ S2, prodWeight p y
      ≤ (∑ y ∈ S1, prodWeight p y) + ∑ y ∈ S2, prodWeight p y := by
    have hinter : 0 ≤ ∑ y ∈ S1 ∩ S2, prodWeight p y :=
      Finset.sum_nonneg fun y _ => prodWeight_nonneg hp y
    have := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun y => prodWeight p y)
    linarith
  linarith

end BRTC.CART.FiniteMcDiarmid
