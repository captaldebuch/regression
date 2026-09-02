import Mathlib

/-!
# Exact finite algebra for product laws

This module is the *exact finite algebra* layer of the recursive midpoint CART
development.  It contains no probability theory beyond finite sums: a product
law on a finite product `ι → α` is a family of coordinate weights
`w : ι → α → ℝ`, and

  `prodExp w f = ∑ x, (∏ i, w i (x i)) * f x`

is the associated expectation.  Everything used later about the exactly
balanced dyadic design *and* about the independent Rademacher noise is an
instance of the four facts proved here:

* `prodExp_prod`    — expectation of a product of coordinate functions
                      factorises;
* `prodExp_single`  — one-coordinate expectation;
* `prodExp_pair`    — two distinct coordinates are uncorrelated;
* `prodExp_linear_sq` — the exact second moment of a linear form,
                      `E[(∑ cᵢ fᵢ)²] = (∑ cᵢ μᵢ)² + ∑ cᵢ² vᵢ`.

The last identity is what produces, with no approximation whatsoever, the
"population gain plus `σ²/N`" formula for the expected empirical CART gain.
-/

namespace BRTC.CART.RML

open Finset

section ProductExpectation

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Expectation with respect to the product law with coordinate weights `w`. -/
noncomputable def prodExp (w : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ x : ι → α, (∏ i, w i (x i)) * f x

/-- A family of coordinate weights is a *probability* family when each
coordinate law is nonnegative with total mass one. -/
structure IsProbFamily (w : ι → α → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ w i a
  total : ∀ i, ∑ a, w i a = 1

/-- Expectation of a product of one-coordinate functions factorises. -/
theorem prodExp_prod (w : ι → α → ℝ) (g : ι → α → ℝ) :
    prodExp w (fun x => ∏ i, g i (x i)) = ∏ i, ∑ a, w i a * g i a := by
  classical
  have h := Finset.prod_univ_sum (κ := fun _ : ι => α) (fun _ => (univ : Finset α))
    (fun i a => w i a * g i a)
  rw [prodExp]
  rw [h, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib]

/-- Expectation of a constant. -/
theorem prodExp_const (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (c : ℝ) :
    prodExp w (fun _ => c) = c := by
  classical
  have := prodExp_prod w (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, hw, Finset.prod_const_one] at this
  have h2 : prodExp w (fun _ => c) = c * prodExp w (fun _ => (1:ℝ)) := by
    rw [prodExp, prodExp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2, this, mul_one]

/-- Linearity of `prodExp` over a finite sum of functions. -/
theorem prodExp_sum {κ : Type*} (w : ι → α → ℝ) (s : Finset κ)
    (F : κ → (ι → α) → ℝ) :
    prodExp w (fun x => ∑ t ∈ s, F t x) = ∑ t ∈ s, prodExp w (F t) := by
  classical
  simp only [prodExp, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- `prodExp` commutes with scalar multiples. -/
theorem prodExp_smul (w : ι → α → ℝ) (c : ℝ) (f : (ι → α) → ℝ) :
    prodExp w (fun x => c * f x) = c * prodExp w f := by
  simp only [prodExp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `prodExp` is additive. -/
theorem prodExp_add (w : ι → α → ℝ) (f g : (ι → α) → ℝ) :
    prodExp w (fun x => f x + g x) = prodExp w f + prodExp w g := by
  simp only [prodExp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- One-coordinate expectation. -/
theorem prodExp_single (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i : ι) (g : α → ℝ) :
    prodExp w (fun x => g (x i)) = ∑ a, w i a * g a := by
  classical
  have h := prodExp_prod w (fun j => if j = i then g else fun _ => (1 : ℝ))
  have hl : (fun x : ι → α => ∏ j, (if j = i then g else fun _ => (1:ℝ)) (x j))
      = fun x : ι → α => g (x i) := by
    funext x
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hr : (∏ j, ∑ a, w j a * (if j = i then g else fun _ => (1:ℝ)) a)
      = ∑ a, w i a * g a := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, hw j]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hl] at h
  rw [h, hr]

/-- Two distinct coordinates are uncorrelated. -/
theorem prodExp_pair (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    {i j : ι} (hij : i ≠ j) (g h : α → ℝ) :
    prodExp w (fun x => g (x i) * h (x j))
      = (∑ a, w i a * g a) * (∑ a, w j a * h a) := by
  classical
  have hp := prodExp_prod w
    (fun t => if t = i then g else if t = j then h else fun _ => (1 : ℝ))
  have hl : (fun x : ι → α =>
        ∏ t, (if t = i then g else if t = j then h else fun _ => (1:ℝ)) (x t))
      = fun x : ι → α => g (x i) * h (x j) := by
    funext x
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have h1 : ∏ t ∈ univ.erase i,
        (if t = i then g else if t = j then h else fun _ => (1:ℝ)) (x t) = h (x j) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have : ∏ t ∈ (univ.erase i).erase j,
          (if t = i then g else if t = j then h else fun _ => (1:ℝ)) (x t) = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at ht
        simp [ht.1, ht.2.1]
      rw [this, one_mul]
      simp [hij.symm]
    rw [h1]
    simp [mul_comm]
  have hr : (∏ t, ∑ a, w t a *
        (if t = i then g else if t = j then h else fun _ => (1:ℝ)) a)
      = (∑ a, w i a * g a) * (∑ a, w j a * h a) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have h1 : ∏ t ∈ univ.erase i, ∑ a, w t a *
        (if t = i then g else if t = j then h else fun _ => (1:ℝ)) a
        = ∑ a, w j a * h a := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have : ∏ t ∈ (univ.erase i).erase j, ∑ a, w t a *
          (if t = i then g else if t = j then h else fun _ => (1:ℝ)) a = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at ht
        simp [ht.1, ht.2.1, hw t]
      rw [this, one_mul]
      simp [hij.symm]
    rw [h1]
    simp [mul_comm]
  rw [hl] at hp
  rw [hp, hr]

/-- **Exact second moment of a linear form under a product law.**

With `μ i = ∑ a, w i a * f i a` the coordinate mean and
`v i = (∑ a, w i a * (f i a)^2) - (μ i)^2` the coordinate variance,

  `E[(∑ i, c i * f i (x i))²] = (∑ i, c i * μ i)² + ∑ i, (c i)² * v i`.

No inequality and no asymptotics: this is an identity. -/
theorem prodExp_linear_sq (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (c : ι → ℝ) (f : ι → α → ℝ) :
    prodExp w (fun x => (∑ i, c i * f i (x i))^2)
      = (∑ i, c i * (∑ a, w i a * f i a))^2
        + ∑ i, (c i)^2 * ((∑ a, w i a * (f i a)^2) - (∑ a, w i a * f i a)^2) := by
  classical
  set mu : ι → ℝ := fun i => ∑ a, w i a * f i a with hmu
  have hexp : ∀ x : ι → α, (∑ i, c i * f i (x i))^2
      = ∑ i, ∑ j, (c i * f i (x i)) * (c j * f j (x j)) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
  have h1 : prodExp w (fun x => (∑ i, c i * f i (x i))^2)
      = ∑ i, ∑ j, prodExp w (fun x => (c i * f i (x i)) * (c j * f j (x j))) := by
    calc prodExp w (fun x => (∑ i, c i * f i (x i))^2)
        = prodExp w (fun x => ∑ i, ∑ j, (c i * f i (x i)) * (c j * f j (x j))) := by
          simp only [hexp]
      _ = ∑ i, prodExp w (fun x => ∑ j, (c i * f i (x i)) * (c j * f j (x j))) :=
          prodExp_sum w univ _
      _ = ∑ i, ∑ j, prodExp w (fun x => (c i * f i (x i)) * (c j * f j (x j))) :=
          Finset.sum_congr rfl fun i _ => prodExp_sum w univ _
  have hterm : ∀ i j : ι, prodExp w (fun x => (c i * f i (x i)) * (c j * f j (x j)))
      = c i * c j * mu i * mu j
        + (if i = j then (c i)^2 * ((∑ a, w i a * (f i a)^2) - (mu i)^2) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have : (fun x : ι → α => (c i * f i (x i)) * (c i * f i (x i)))
          = fun x : ι → α => (c i)^2 * ((fun a => (f i a)^2) (x i)) := by
        funext x; ring
      rw [this, prodExp_smul, prodExp_single w hw i (fun a => (f i a)^2)]
      simp [hmu]
      ring
    · have : (fun x : ι → α => (c i * f i (x i)) * (c j * f j (x j)))
          = fun x : ι → α => (c i * c j) * (f i (x i) * f j (x j)) := by
        funext x; ring
      rw [this, prodExp_smul, prodExp_pair w hw hij (f i) (f j)]
      simp [hij, hmu]
      ring
  rw [h1]
  have h2 : ∑ i, ∑ j, prodExp w (fun x => (c i * f i (x i)) * (c j * f j (x j)))
      = (∑ i, ∑ j, c i * c j * mu i * mu j)
        + ∑ i, (c i)^2 * ((∑ a, w i a * (f i a)^2) - (mu i)^2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun j _ => hterm i j), Finset.sum_add_distrib]
    congr 1
    simp
  rw [h2]
  congr 1
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The mean of a linear form under a product law. -/
theorem prodExp_linear (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (c : ι → ℝ) (f : ι → α → ℝ) :
    prodExp w (fun x => ∑ i, c i * f i (x i))
      = ∑ i, c i * (∑ a, w i a * f i a) := by
  rw [prodExp_sum w univ (fun i x => c i * f i (x i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [prodExp_smul, prodExp_single w hw i (f i)]

end ProductExpectation

end BRTC.CART.RML
