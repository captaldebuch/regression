import Mathlib
import BRTC.CART.SBVFiniteConditioning

/-!
# A finite L2 majorant for the exact SBV H2.1 quantity

Building on the exact conditioning model of `BRTC.CART.SBVFiniteConditioning`,
this module distinguishes the Scornet--Biau--Vert quantity

  `(E[ max_{i ≠ j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}| ])²`

from its stronger L2 majorant

  `E[ max_{i ≠ j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|² ]`

and proves its basic structural properties.

Three structural requirements are respected *by construction*:

* there is **one** common response vector `y : Fin n → resp`; the pair `(i,j)`
  reads off its own coordinates `y i`, `y j` from that single vector;
* the maximum over the index pairs is a `Finset.sup'` taken **pointwise in
  `(b,y)`**, i.e. strictly inside both expectations;
* the centering constants are the exact conditional means `psiMean` of
  `BRTC.CART.SBVFiniteConditioning`, not surrogate constants.

## Main results

* `sbvH2Exact_le_l2`, `sbvH2Exact_le_of_osc` — the exact source quantity is
  bounded by the L2 envelope, by two finite Cauchy--Schwarz steps;
* `h2AtBase_le_of_osc`, `h2Exact_le_of_osc` — the L2 envelope: if every pair
  functional has oscillation at most `D` in the conditioned response pair, then
  the H2 quantity is at most `D²`.  (No constant `4`, `16` or `64` is inherited
  from anywhere: `D` is whatever the locality analysis supplies.)
* `expSq_le_h2AtBase` — every *individual* pair second moment is dominated by
  the common-configuration quantity.
* `common_max_exceeds_max_of_expectations` — a finite counterexample showing the
  domination can be strict, so the common-configuration maximum may **not** be
  replaced by a maximum of separate expectations.
-/

namespace BRTC.CART.SBVExact

open Finset

variable {base resp : Type*}

section Quantity

variable [Fintype resp] [DecidableEq resp] {n : ℕ}

/-- The index pairs `i ≠ j`. -/
def pairSet (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)

@[simp] lemma mem_pairSet {p : Fin n × Fin n} : p ∈ pairSet n ↔ p.1 ≠ p.2 := by
  simp [pairSet]

lemma pairSet_nonempty (h : 2 ≤ n) : (pairSet n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [pairSet, Fin.ext_iff]

/-- `max_{i ≠ j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|`, evaluated at one common base
state `b` and one common response vector `y`. -/
noncomputable def h2Max (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) (y : Fin n → resp)
    (hne : (pairSet n).Nonempty) : ℝ :=
  (pairSet n).sup' hne
    (fun p => |psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2|)

/-- The exact finite H2 quantity at a fixed base state:
`E_y[ max_{i≠j} |ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|² ]`, the maximum being inside. -/
noncomputable def h2AtBase (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base)
    (hne : (pairSet n).Nonempty) : ℝ :=
  ∑ y, fullWeight w b y * (h2Max w Z Z' b y hne) ^ 2

/-- The exact finite H2 quantity, averaged over the law `pb` of the base state
`(X, Θ, Θ', X₁,…,X_n)`. -/
noncomputable def h2Exact [Fintype base] (pb : base → ℝ) (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (hne : (pairSet n).Nonempty) : ℝ :=
  ∑ b, pb b * h2AtBase w Z Z' b hne

/-- Conditional first moment of the pointwise maximum at a fixed base state. -/
noncomputable def h2MeanAtBase (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base)
    (hne : (pairSet n).Nonempty) : ℝ :=
  ∑ y, fullWeight w b y * h2Max w Z Z' b y hne

/-- The exact finite counterpart of SBV (H2.1), before multiplication by its
logarithmic prefactor.  In the source the square is outside the expectation. -/
noncomputable def sbvH2Exact [Fintype base] (pb : base → ℝ)
    (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ)
    (hne : (pairSet n).Nonempty) : ℝ :=
  (∑ b, pb b * h2MeanAtBase w Z Z' b hne) ^ 2

lemma h2Max_nonneg (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base) (y : Fin n → resp)
    (hne : (pairSet n).Nonempty) : 0 ≤ h2Max w Z Z' b y hne := by
  obtain ⟨p, hp⟩ := hne
  rw [h2Max]
  exact le_trans (abs_nonneg _) (Finset.le_sup'
    (fun p : Fin n × Fin n =>
      |psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2|) hp)

lemma h2AtBase_nonneg (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base)
    (hne : (pairSet n).Nonempty) (hwnn : ∀ k r, 0 ≤ w b k r) :
    0 ≤ h2AtBase w Z Z' b hne := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (sq_nonneg _)
  exact Finset.prod_nonneg fun k _ => hwnn k (y k)

/-- Finite conditional Cauchy--Schwarz: the square of the conditional first
moment is bounded by the conditional second moment. -/
theorem h2MeanAtBase_sq_le_h2AtBase (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base)
    (hne : (pairSet n).Nonempty) (hw : ∀ k, ∑ r, w b k r = 1)
    (hwnn : ∀ k r, 0 ≤ w b k r) :
    (h2MeanAtBase w Z Z' b hne) ^ 2 ≤ h2AtBase w Z Z' b hne := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    (Finset.univ : Finset (Fin n → resp))
    (r := fun y => fullWeight w b y * h2Max w Z Z' b y hne)
    (f := fun y => fullWeight w b y)
    (g := fun y => fullWeight w b y * (h2Max w Z Z' b y hne) ^ 2)
    (fun y _ => Finset.prod_nonneg fun k _ => hwnn k (y k))
    (fun y _ => mul_nonneg (Finset.prod_nonneg fun k _ => hwnn k (y k)) (sq_nonneg _))
    (fun y _ => by ring)
  rw [sum_fullWeight w b hw, one_mul] at hcs
  simpa [h2MeanAtBase, h2AtBase] using hcs

/-- The exact finite SBV quantity is bounded by the stronger L2 envelope. -/
theorem sbvH2Exact_le_l2 [Fintype base] (pb : base → ℝ)
    (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ)
    (hne : (pairSet n).Nonempty) (hpb : ∀ b, 0 ≤ pb b)
    (hpbsum : ∑ b, pb b = 1) (hw : ∀ b k, ∑ r, w b k r = 1)
    (hwnn : ∀ b k r, 0 ≤ w b k r) :
    sbvH2Exact pb w Z Z' hne ≤ h2Exact pb w Z Z' hne := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    (Finset.univ : Finset base)
    (r := fun b => pb b * h2MeanAtBase w Z Z' b hne)
    (f := pb)
    (g := fun b => pb b * (h2MeanAtBase w Z Z' b hne) ^ 2)
    (fun b _ => hpb b)
    (fun b _ => mul_nonneg (hpb b) (sq_nonneg _))
    (fun b _ => by ring)
  rw [hpbsum, one_mul] at hcs
  refine hcs.trans ?_
  simpa [sbvH2Exact, h2Exact] using
    (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left
        (h2MeanAtBase_sq_le_h2AtBase w Z Z' b hne (hw b) (hwnn b)) (hpb b))

/-- **The envelope.**  If, for every index pair, the conditional functional
`ψ_{i,j}(·,·)` oscillates by at most `D` as the conditioned response pair
varies, then the exact H2 quantity at the base state `b` is at most `D²`. -/
theorem h2AtBase_le_of_osc (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base)
    (hne : (pairSet n).Nonempty)
    (hw : ∀ k, ∑ r, w b k r = 1) (hwnn : ∀ k r, 0 ≤ w b k r)
    (D : ℝ)
    (hosc : ∀ p ∈ pairSet n, ∀ yi yj yi' yj' : resp,
      |psiCond w Z Z' b p.1 p.2 yi yj - psiCond w Z Z' b p.1 p.2 yi' yj'| ≤ D) :
    h2AtBase w Z Z' b hne ≤ D ^ 2 := by
  have hmax : ∀ y : Fin n → resp, h2Max w Z Z' b y hne ≤ D := by
    intro y
    rw [h2Max]
    refine Finset.sup'_le _ _ fun p hp => ?_
    exact abs_psiCond_sub_psiMean_le w Z Z' b hw hwnn D (hosc p hp) (y p.1) (y p.2)
  calc h2AtBase w Z Z' b hne
      ≤ ∑ y, fullWeight w b y * D ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => hwnn k (y k))
        exact pow_le_pow_left₀ (h2Max_nonneg w Z Z' b y hne) (hmax y) 2
    _ = D ^ 2 := by rw [← Finset.sum_mul, sum_fullWeight w b hw, one_mul]

/-- The same envelope after averaging over the base state. -/
theorem h2Exact_le_of_osc [Fintype base] (pb : base → ℝ) (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (hne : (pairSet n).Nonempty)
    (hpb : ∀ b, 0 ≤ pb b) (hpbsum : ∑ b, pb b = 1)
    (hw : ∀ b k, ∑ r, w b k r = 1) (hwnn : ∀ b k r, 0 ≤ w b k r)
    (D : ℝ)
    (hosc : ∀ b, ∀ p ∈ pairSet n, ∀ yi yj yi' yj' : resp,
      |psiCond w Z Z' b p.1 p.2 yi yj - psiCond w Z Z' b p.1 p.2 yi' yj'| ≤ D) :
    h2Exact pb w Z Z' hne ≤ D ^ 2 := by
  calc h2Exact pb w Z Z' hne ≤ ∑ b, pb b * D ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left
          (h2AtBase_le_of_osc w Z Z' b hne (hw b) (hwnn b) D (hosc b)) (hpb b)
    _ = D ^ 2 := by rw [← Finset.sum_mul, hpbsum, one_mul]

/-- Oscillation control implies the exact finite SBV (H2.1) bound. -/
theorem sbvH2Exact_le_of_osc [Fintype base] (pb : base → ℝ)
    (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ)
    (hne : (pairSet n).Nonempty) (hpb : ∀ b, 0 ≤ pb b)
    (hpbsum : ∑ b, pb b = 1) (hw : ∀ b k, ∑ r, w b k r = 1)
    (hwnn : ∀ b k r, 0 ≤ w b k r) (D : ℝ)
    (hosc : ∀ b, ∀ p ∈ pairSet n, ∀ yi yj yi' yj' : resp,
      |psiCond w Z Z' b p.1 p.2 yi yj - psiCond w Z Z' b p.1 p.2 yi' yj'| ≤ D) :
    sbvH2Exact pb w Z Z' hne ≤ D ^ 2 :=
  (sbvH2Exact_le_l2 pb w Z Z' hne hpb hpbsum hw hwnn).trans
    (h2Exact_le_of_osc pb w Z Z' hne hpb hpbsum hw hwnn D hosc)

/-- **The maximum is inside.**  Each individual pair's centered second moment is
dominated by the common-configuration quantity. -/
theorem expSq_le_h2AtBase (w : base → Fin n → resp → ℝ)
    (Z Z' : base → (Fin n → resp) → Fin n → ℝ) (b : base)
    (hne : (pairSet n).Nonempty) (hwnn : ∀ k r, 0 ≤ w b k r)
    {p : Fin n × Fin n} (hp : p ∈ pairSet n) :
    respExp w b (fun y =>
        (psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2) ^ 2)
      ≤ h2AtBase w Z Z' b hne := by
  refine Finset.sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => hwnn k (y k))
  have h1 : |psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2|
      ≤ h2Max w Z Z' b y hne := by
    rw [h2Max]
    exact Finset.le_sup'
      (fun p : Fin n × Fin n =>
        |psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2|) hp
  calc (psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2) ^ 2
      = |psiCond w Z Z' b p.1 p.2 (y p.1) (y p.2) - psiMean w Z Z' b p.1 p.2| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (h2Max w Z Z' b y hne) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

end Quantity

section MaximumInside

/-- **The common-configuration maximum is not a maximum of separate
expectations.**

Three equally likely common configurations and two index pairs, each pair
functional centered (conditional mean zero).  Each individual centered second
moment equals `2`, while the quantity with the maximum *inside* the expectation
equals `3`.  Hence

  `max_{pairs} E[ |ψ − ψ̄|² ]  <  E[ max_{pairs} |ψ − ψ̄|² ]`,

and replacing the H2.1 quantity by a maximum of separate expectations (or by
evaluating different pairs on unrelated configurations) strictly understates
it. -/
theorem common_max_exceeds_max_of_expectations :
    ∃ (pw : Fin 3 → ℝ) (g : Fin 2 → Fin 3 → ℝ),
      (∀ a, 0 ≤ pw a) ∧ (∑ a, pw a = 1) ∧
      (∀ j, ∑ a, pw a * g j a = 0) ∧
      max (∑ a, pw a * (g 0 a) ^ 2) (∑ a, pw a * (g 1 a) ^ 2)
        < ∑ a, pw a * (max |g 0 a| |g 1 a|) ^ 2 := by
  refine ⟨fun _ => 1/3, ![![2,-1,-1], ![-1,2,-1]], fun _ => by norm_num, by
        norm_num [Fin.sum_univ_three], ?_, ?_⟩
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      abs_of_nonneg, abs_of_nonpos]

end MaximumInside

/-! ## A concrete instance of the exact model

The counterexample above is stated for abstract weights and centered pair
functionals.  The section below realises it *inside the exact SBV model itself*:
a completely explicit conditioning base, response law and connection indicators
for which every object (`psiCond`, `psiMean`, `h2Max`, `h2AtBase`) is computed
in closed form.  The same instance is reused in
`BRTC/CART/SBVEnvelopeEquivalence.lean`.

* base state: `Unit` (one value of `(X, Θ, Θ', X₁, X₂)`);
* `n = 2` sample points, response alphabet `Fin 2`, uniform conditional law
  `exW _ k r = 1/2` (a genuine probability weight: it is nonnegative and sums
  to one);
* `exZ' ≡ 1`, and `exZ` depends on the *whole* response vector, as a
  response-dependent CART tree does.
-/

section ConcreteModel

open Finset

/-- The value of `Z_i` for the first index of the concrete instance. -/
def exGA (a b : Fin 2) : ℝ := if a = 0 then (if b = 0 then 2 else 0) else -1

/-- The value of `Z_i` for the second index of the concrete instance. -/
def exGB (a b : Fin 2) : ℝ := if a = 0 then (if b = 0 then 0 else 2) else -1

/-- Uniform conditional response law of the concrete instance. -/
noncomputable def exW : Unit → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1/2

/-- First connection indicator (a bounded response-dependent statistic). -/
def exZ : Unit → (Fin 2 → Fin 2) → Fin 2 → ℝ :=
  fun _ y k => if k = 0 then exGA (y 0) (y 1) else exGB (y 0) (y 1)

/-- Second connection indicator (the `Θ'`-copy), constant here. -/
def exZ' : Unit → (Fin 2 → Fin 2) → Fin 2 → ℝ := fun _ _ _ => 1

lemma exW_nonneg (k r : Fin 2) : 0 ≤ exW () k r := by norm_num [exW]

lemma exW_sum (k : Fin 2) : ∑ r, exW () k r = 1 := by simp [exW]

lemma sum_pi_two (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ y, F y = F ![0,0] + F ![0,1] + F ![1,0] + F ![1,1] := by
  rw [← (piFinTwoEquiv (fun _ => Fin 2)).symm.sum_comp F]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, piFinTwoEquiv]
  rw [← add_assoc]
  rfl

lemma exFixedPair01 (yi yj : Fin 2) : fixedPair (n := 2) 0 1 yi yj = {![yi,yj]} := by
  fin_cases yi <;> fin_cases yj <;> decide

lemma exFixedPair10 (yi yj : Fin 2) : fixedPair (n := 2) 1 0 yi yj = {![yj,yi]} := by
  fin_cases yi <;> fin_cases yj <;> decide

lemma exRestWeight (y : Fin 2 → Fin 2) {i j : Fin 2} (hij : i ≠ j) :
    restWeight exW () i j y = 1 := by
  have h : ((univ.erase i).erase j) = (∅ : Finset (Fin 2)) := by
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  simp [restWeight, h]

lemma exFullWeight (y : Fin 2 → Fin 2) : fullWeight exW () y = 1/4 := by
  simp [fullWeight, exW]
  norm_num

lemma exPsiCond01 (yi yj : Fin 2) :
    psiCond exW exZ exZ' () 0 1 yi yj = exGA yi yj := by
  rw [psiCond, exFixedPair01, Finset.sum_singleton, exRestWeight _ (by decide)]
  simp [exZ, exZ']

lemma exPsiCond10 (yi yj : Fin 2) :
    psiCond exW exZ exZ' () 1 0 yi yj = exGB yj yi := by
  rw [psiCond, exFixedPair10, Finset.sum_singleton, exRestWeight _ (by decide)]
  simp [exZ, exZ']

lemma exPsiMean01 : psiMean exW exZ exZ' () 0 1 = 0 := by
  rw [psiMean]
  simp only [exPsiCond01, exW, Fin.sum_univ_two]
  norm_num [exGA]

lemma exPsiMean10 : psiMean exW exZ exZ' () 1 0 = 0 := by
  rw [psiMean]
  simp only [exPsiCond10, exW, Fin.sum_univ_two]
  norm_num [exGB]

lemma exPairSet : pairSet 2 = {((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} := by
  decide

lemma exPairSetNonempty : (pairSet 2).Nonempty := pairSet_nonempty (by norm_num)

lemma exSup'Pair (f : Fin 2 × Fin 2 → ℝ) (hne : (pairSet 2).Nonempty) :
    (pairSet 2).sup' hne f = max (f (0,1)) (f (1,0)) := by
  rw [Finset.sup'_congr hne exPairSet (fun _ _ => rfl)]
  simp [Finset.sup'_insert, Finset.sup'_singleton]

lemma exH2Max (y : Fin 2 → Fin 2) (hne : (pairSet 2).Nonempty) :
    h2Max exW exZ exZ' () y hne = max |exGA (y 0) (y 1)| |exGB (y 0) (y 1)| := by
  rw [h2Max, exSup'Pair]
  simp only [exPsiCond01, exPsiCond10, exPsiMean01, exPsiMean10, sub_zero]

/-- The exact H2 quantity of the concrete instance, computed in closed form. -/
theorem exH2AtBase (hne : (pairSet 2).Nonempty) :
    h2AtBase exW exZ exZ' () hne = 5/2 := by
  rw [h2AtBase]
  simp only [exFullWeight, exH2Max]
  rw [sum_pi_two]
  norm_num [exGA, exGB]

/-- Each individual pair second moment of the concrete instance equals `3/2`. -/
theorem exPairSecondMoment (p : Fin 2 × Fin 2) (hp : p ∈ pairSet 2) :
    respExp exW ()
        (fun y => (psiCond exW exZ exZ' () p.1 p.2 (y p.1) (y p.2)
          - psiMean exW exZ exZ' () p.1 p.2) ^ 2) = 3/2 := by
  rw [exPairSet] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp <;> subst hp <;>
    · rw [respExp]
      simp only [exFullWeight, exPsiCond01, exPsiCond10, exPsiMean01, exPsiMean10,
        sub_zero]
      rw [sum_pi_two]
      norm_num [exGA, exGB]

/-- **The exact statement of "the maximum stays inside", inside the exact
model.**  For the concrete instance every individual pair second moment
`E[|ψ_{i,j}(Y_i,Y_j) − ψ_{i,j}|²]` equals `3/2`, while the exact H2 quantity —
the expectation of the maximum over pairs evaluated at *one common* response
vector — equals `5/2`.  So replacing the H2.1 quantity by a maximum of separate
expectations strictly understates it. -/
theorem exact_common_max_exceeds_max_of_expectations :
    (∀ p ∈ pairSet 2, respExp exW ()
        (fun y => (psiCond exW exZ exZ' () p.1 p.2 (y p.1) (y p.2)
          - psiMean exW exZ exZ' () p.1 p.2) ^ 2) = 3/2) ∧
      h2AtBase exW exZ exZ' () exPairSetNonempty = 5/2 ∧
      (3 : ℝ)/2 < 5/2 :=
  ⟨exPairSecondMoment, exH2AtBase _, by norm_num⟩

end ConcreteModel

#print axioms h2AtBase_le_of_osc
#print axioms h2Exact_le_of_osc
#print axioms h2MeanAtBase_sq_le_h2AtBase
#print axioms sbvH2Exact_le_l2
#print axioms sbvH2Exact_le_of_osc
#print axioms expSq_le_h2AtBase
#print axioms common_max_exceeds_max_of_expectations
#print axioms exH2AtBase
#print axioms exact_common_max_exceeds_max_of_expectations

end BRTC.CART.SBVExact
