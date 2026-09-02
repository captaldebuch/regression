import Mathlib

/-!
# The exact finite Scornet–Biau–Vert conditioning model

Scornet, Biau and Vert (2015) condition on the base state

  `(X, Θ, Θ', X₁, …, X_n)`

and define, with `Z_i = 1{X ↔_Θ X_i}` and `Z'_j = 1{X ↔_{Θ'} X_j}`,

  `ψ_{i,j}(Y_i,Y_j) = E[Z_i Z'_j | X, Θ, Θ', X₁,…,X_n, Y_i, Y_j]`,
  `ψ_{i,j}          = E[Z_i Z'_j | X, Θ, Θ', X₁,…,X_n]`.

This module builds the *exact* finite probability-space counterpart of these two
objects.  Nothing here is an abstract surrogate: the conditioning base, the
response vector and the two connection indicators are explicit, and the
conditional expectations are explicit finite sums with complete probability
weights.

## The model

* `base` — a state `b` representing the whole conditioning base
  `(X, Θ, Θ', X₁,…,X_n)`.  Both tree randomizations `Θ, Θ'` are part of `b`,
  exactly as in SBV.
* `resp` — a finite response alphabet;  `y : Fin n → resp` is the **one common
  response vector** `(Y_1,…,Y_n)`.  There is a single `y`; different index pairs
  are *not* modelled by independent copies.
* `w b k r` — the conditional law of `Y_k` given `b`; the response coordinates
  are conditionally independent given `b`, so the conditional law of the vector
  is the product `fullWeight w b y = ∏ k, w b k (y k)`.
* `Z b y i` and `Z' b y j` — the two connection indicators; they may depend on
  the whole response vector (through the response-dependent CART tree) and on
  the base state.

## The two conditional objects

* `psiCond w Z Z' b i j yi yj` sums over the coordinates of `y` *other than*
  `i` and `j`, with `y i = yi` and `y j = yj` held fixed, against the
  conditional product weight `restWeight` of those remaining coordinates.  This
  is `E[Z_i Z'_j | b, Y_i, Y_j]`.
* `psiMean w Z Z' b i j` averages `psiCond` over the pair `(Y_i,Y_j)` against
  its own product law.  This is `E[Z_i Z'_j | b]`.

## Main results

* `sum_restWeight` — the remaining-coordinate weights are a probability law
  (total mass one), so `psiCond` really is a conditional expectation.
* `psiMean_eq_respExp` — the tower identity: `ψ_{i,j}` equals the full
  response-vector expectation of `Z_i Z'_j` at fixed base state.
* `respExp_psiCond_eq_psiMean` — averaging `ψ_{i,j}(Y_i,Y_j)` over the *common
  response vector* returns `ψ_{i,j}`.
* `respExp_centered_psiCond_eq_zero` — the centered quantity has conditional
  mean zero at every fixed `b, i, j`.
-/

namespace BRTC.CART.SBVExact

open Finset

variable {base resp : Type*}

section Model

variable [Fintype resp] [DecidableEq resp] {n : ℕ}

/-- The conditional law of the response vector given the base state `b`:
the product of the conditional coordinate laws `w b k`. -/
noncomputable def fullWeight (w : base → Fin n → resp → ℝ) (b : base)
    (y : Fin n → resp) : ℝ := ∏ k, w b k (y k)

/-- The conditional law of the response coordinates *other than* `i` and `j`. -/
noncomputable def restWeight (w : base → Fin n → resp → ℝ) (b : base) (i j : Fin n)
    (y : Fin n → resp) : ℝ := ∏ k ∈ (univ.erase i).erase j, w b k (y k)

/-- The set of response vectors with the pair coordinates pinned:
`y i = yi` and `y j = yj`. -/
def fixedPair (i j : Fin n) (yi yj : resp) : Finset (Fin n → resp) :=
  univ.filter (fun y => y i = yi ∧ y j = yj)

@[simp] lemma mem_fixedPair {i j : Fin n} {yi yj : resp} {y : Fin n → resp} :
    y ∈ fixedPair i j yi yj ↔ y i = yi ∧ y j = yj := by
  simp [fixedPair]

lemma fixedPair_eq_piFinset {i j : Fin n} (hij : i ≠ j) (yi yj : resp) :
    fixedPair i j yi yj
      = Fintype.piFinset (fun k => if k = i then {yi} else if k = j then {yj} else univ) := by
  ext y
  simp only [mem_fixedPair, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k = i
    · subst hk; simp [h1]
    · by_cases hk2 : k = j
      · subst hk2; simp [hk, h2]
      · simp [hk, hk2]
  · intro h
    have hi := h i
    have hj := h j
    simp only [Finset.mem_singleton, reduceIte] at hi
    simp only [if_neg (Ne.symm hij), Finset.mem_singleton, reduceIte] at hj
    exact ⟨hi, hj⟩

omit [Fintype resp] [DecidableEq resp] in
lemma restWeight_eq_prod (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (y : Fin n → resp) :
    restWeight w b i j y = ∏ k, (if k = i ∨ k = j then (1:ℝ) else w b k (y k)) := by
  have h1 : ∀ k ∈ (univ.erase i).erase j,
      w b k (y k) = (if k = i ∨ k = j then (1:ℝ) else w b k (y k)) := by
    intro k hk
    simp only [mem_erase, mem_univ, and_true] at hk
    rw [if_neg (by tauto)]
  rw [restWeight, Finset.prod_congr rfl h1]
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro k _ hk
  simp only [mem_erase, mem_univ, and_true, not_and_or, not_not] at hk
  rcases hk with hk | hk
  · rw [if_pos (Or.inr hk)]
  · rw [if_pos (Or.inl hk)]

/-- **The remaining-coordinate weights form a probability law.**  Hence
`psiCond` below is a genuine conditional expectation. -/
lemma sum_restWeight (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (hw : ∀ k, ∑ r, w b k r = 1) (yi yj : resp) :
    ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y = 1 := by
  classical
  rw [fixedPair_eq_piFinset hij]
  rw [Finset.sum_congr rfl (fun y _ => restWeight_eq_prod w b y)]
  rw [← Finset.prod_univ_sum
      (t := fun k : Fin n => if k = i then ({yi} : Finset resp) else if k = j then {yj} else univ)
      (f := fun k r => if k = i ∨ k = j then (1:ℝ) else w b k r)]
  refine Finset.prod_eq_one ?_
  intro k _
  by_cases hk : k = i
  · subst hk; simp
  · by_cases hk2 : k = j
    · subst hk2; simp [hk]
    · simp [hk, hk2, hw k]

omit [Fintype resp] [DecidableEq resp] in
lemma fullWeight_factor (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (y : Fin n → resp) :
    fullWeight w b y = w b i (y i) * (w b j (y j) * restWeight w b i j y) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
  rw [fullWeight, restWeight,
    ← Finset.mul_prod_erase univ (fun k => w b k (y k)) (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) (fun k => w b k (y k)) hj]

omit [DecidableEq resp] in
/-- The conditional law of the whole response vector has total mass one. -/
lemma sum_fullWeight (w : base → Fin n → resp → ℝ) (b : base)
    (hw : ∀ k, ∑ r, w b k r = 1) :
    ∑ y, fullWeight w b y = 1 := by
  classical
  have h : (univ : Finset (Fin n → resp)) = Fintype.piFinset (fun _ => univ) :=
    (Fintype.piFinset_univ).symm
  simp only [fullWeight]
  rw [h, ← Finset.prod_univ_sum (t := fun _ : Fin n => (univ : Finset resp))
      (f := fun k r => w b k r)]
  exact Finset.prod_eq_one fun k _ => hw k

/-- The pair coordinates carry their own product law. -/
lemma sum_fixedPair_fullWeight (w : base → Fin n → resp → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (hw : ∀ k, ∑ r, w b k r = 1) (yi yj : resp) :
    ∑ y ∈ fixedPair i j yi yj, fullWeight w b y = w b i yi * w b j yj := by
  have hcongr : ∀ y ∈ fixedPair i j yi yj,
      fullWeight w b y = (w b i yi * w b j yj) * restWeight w b i j y := by
    intro y hy
    rw [mem_fixedPair] at hy
    rw [fullWeight_factor w b hij y, hy.1, hy.2]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_restWeight w b hij hw, mul_one]

/-- The fibres `fixedPair i j yi yj` partition the response vectors. -/
lemma sum_pair_fiberwise {i j : Fin n} (F : (Fin n → resp) → ℝ) :
    ∑ yi, ∑ yj, ∑ y ∈ fixedPair i j yi yj, F y = ∑ y, F y := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset (Fin n → resp)) (fun y => (y i, y j)) F,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yi _ => Finset.sum_congr rfl fun yj _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp [fixedPair, Prod.ext_iff]

end Model

section Conditioning

variable [Fintype resp] [DecidableEq resp] {n : ℕ}

/-- `ψ_{i,j}(Y_i,Y_j) = E[Z_i Z'_j | X, Θ, Θ', X₁,…,X_n, Y_i, Y_j]`.

The sum runs over the response coordinates *other than* `i` and `j`, with
`y i = yi` and `y j = yj` held fixed, against the conditional product law
`restWeight` of the remaining coordinates. -/
noncomputable def psiCond (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) (i j : Fin n)
    (yi yj : resp) : ℝ :=
  ∑ y ∈ fixedPair i j yi yj, restWeight w b i j y * (Z b y i * Z' b y j)

/-- `ψ_{i,j} = E[Z_i Z'_j | X, Θ, Θ', X₁,…,X_n]`, obtained by averaging
`psiCond` over the pair `(Y_i, Y_j)` against its own product law. -/
noncomputable def psiMean (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) (i j : Fin n) : ℝ :=
  ∑ yi, ∑ yj, w b i yi * w b j yj * psiCond w Z Z' b i j yi yj

/-- Expectation over the (single, common) response vector at fixed base state. -/
noncomputable def respExp (w : base → Fin n → resp → ℝ) (b : base)
    (F : (Fin n → resp) → ℝ) : ℝ := ∑ y, fullWeight w b y * F y

omit [DecidableEq resp] in
lemma respExp_const (w : base → Fin n → resp → ℝ) (b : base)
    (hw : ∀ k, ∑ r, w b k r = 1) (c : ℝ) :
    respExp w b (fun _ => c) = c := by
  rw [respExp, ← Finset.sum_mul, sum_fullWeight w b hw, one_mul]

omit [DecidableEq resp] in
lemma respExp_sub (w : base → Fin n → resp → ℝ) (b : base) (F G : (Fin n → resp) → ℝ) :
    respExp w b (fun y => F y - G y) = respExp w b F - respExp w b G := by
  simp only [respExp, mul_sub, Finset.sum_sub_distrib]

/-- **Tower identity 1.**  `ψ_{i,j}` is the full response-vector expectation of
`Z_i Z'_j` at fixed base state `b`. -/
theorem psiMean_eq_respExp (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) :
    psiMean w Z Z' b i j = respExp w b (fun y => Z b y i * Z' b y j) := by
  have key : ∀ yi yj : resp,
      w b i yi * w b j yj * psiCond w Z Z' b i j yi yj
        = ∑ y ∈ fixedPair i j yi yj, fullWeight w b y * (Z b y i * Z' b y j) := by
    intro yi yj
    rw [psiCond, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mem_fixedPair] at hy
    rw [fullWeight_factor w b hij y, hy.1, hy.2]
    ring
  rw [psiMean, respExp]
  rw [Finset.sum_congr rfl (fun yi _ => Finset.sum_congr rfl (fun yj _ => key yi yj))]
  exact sum_pair_fiberwise _

/-- **Tower identity 2.**  Averaging `ψ_{i,j}(Y_i,Y_j)` over the common response
vector returns `ψ_{i,j}`. -/
theorem respExp_psiCond_eq_psiMean (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (hw : ∀ k, ∑ r, w b k r = 1) :
    respExp w b (fun y => psiCond w Z Z' b i j (y i) (y j)) = psiMean w Z Z' b i j := by
  have key : ∀ yi yj : resp,
      (∑ y ∈ fixedPair i j yi yj, fullWeight w b y * psiCond w Z Z' b i j (y i) (y j))
        = w b i yi * w b j yj * psiCond w Z Z' b i j yi yj := by
    intro yi yj
    have hcongr : ∀ y ∈ fixedPair i j yi yj,
        fullWeight w b y * psiCond w Z Z' b i j (y i) (y j)
          = fullWeight w b y * psiCond w Z Z' b i j yi yj := by
      intro y hy
      rw [mem_fixedPair] at hy
      rw [hy.1, hy.2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
      sum_fixedPair_fullWeight w b hij hw]
  rw [respExp, ← sum_pair_fiberwise (i := i) (j := j)
    (F := fun y => fullWeight w b y * psiCond w Z Z' b i j (y i) (y j))]
  rw [psiMean]
  exact Finset.sum_congr rfl fun yi _ => Finset.sum_congr rfl fun yj _ => key yi yj

/-- **Centering.**  The centered conditional quantity has conditional mean zero
at every fixed base state and index pair. -/
theorem respExp_centered_psiCond_eq_zero (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) {i j : Fin n}
    (hij : i ≠ j) (hw : ∀ k, ∑ r, w b k r = 1) :
    respExp w b (fun y => psiCond w Z Z' b i j (y i) (y j) - psiMean w Z Z' b i j) = 0 := by
  rw [respExp_sub, respExp_psiCond_eq_psiMean w Z Z' b hij hw,
    respExp_const w b hw, sub_self]

/-- Every value of `psiCond` is within the oscillation bound of `psiMean`:
the mean is a convex average of the conditional values. -/
theorem abs_psiCond_sub_psiMean_le (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) {i j : Fin n}
    (hw : ∀ k, ∑ r, w b k r = 1) (hwnn : ∀ k r, 0 ≤ w b k r)
    (D : ℝ) (hosc : ∀ yi yj yi' yj' : resp,
      |psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j yi' yj'| ≤ D)
    (yi yj : resp) :
    |psiCond w Z Z' b i j yi yj - psiMean w Z Z' b i j| ≤ D := by
  have hsum : ∑ a, ∑ c, w b i a * w b j c = 1 := by
    have : ∀ a : resp, ∑ c, w b i a * w b j c = w b i a := by
      intro a; rw [← Finset.mul_sum, hw j, mul_one]
    rw [Finset.sum_congr rfl (fun a _ => this a), hw i]
  have hrep : psiCond w Z Z' b i j yi yj - psiMean w Z Z' b i j
      = ∑ a, ∑ c, w b i a * w b j c *
          (psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j a c) := by
    have expand : ∀ a c : resp, w b i a * w b j c *
        (psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j a c)
        = (w b i a * w b j c) * psiCond w Z Z' b i j yi yj
          - w b i a * w b j c * psiCond w Z Z' b i j a c := by
      intro a c; ring
    simp only [expand, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    rfl
  rw [hrep]
  calc |∑ a, ∑ c, w b i a * w b j c *
        (psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j a c)|
      ≤ ∑ a, |∑ c, w b i a * w b j c *
        (psiCond w Z Z' b i j yi yj - psiCond w Z Z' b i j a c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ c, w b i a * w b j c * D := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hwnn i a) (hwnn j c))]
        exact mul_le_mul_of_nonneg_left (hosc yi yj a c)
          (mul_nonneg (hwnn i a) (hwnn j c))
    _ = D := by
        rw [Finset.sum_congr rfl (fun a _ => (Finset.sum_mul _ _ _).symm),
          ← Finset.sum_mul, hsum, one_mul]

end Conditioning

#print axioms sum_restWeight
#print axioms psiMean_eq_respExp
#print axioms respExp_psiCond_eq_psiMean
#print axioms respExp_centered_psiCond_eq_zero
#print axioms abs_psiCond_sub_psiMean_le

end BRTC.CART.SBVExact
