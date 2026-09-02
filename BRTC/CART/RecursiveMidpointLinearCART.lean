import BRTC.CART.MidpointDesignGain
import BRTC.CART.NonResonanceMargin
import BRTC.CART.CARTFiniteGridH2Closure

/-!
# Recursive response-dependent midpoint CART for the linear model

This is the assembly module of the "verified Stone" development.  It builds a
**genuinely response-dependent, recursively grown depth-`D` CART tree** on an
exactly balanced dyadic design for the linear model `m(x) = ∑ⱼ θⱼ xⱼ` with
Rademacher noise, and derives — rather than assumes — the split margin, the
cell geometry and the H2.1 response-stability bound.

## Contents

* §1 dyadic cells of the design, their point sets and exact cardinalities;
* §2 the empirical CART score of a midpoint split at a cell, its exact response
  expectation `E[score] = θⱼ² 4^(−rⱼ)/16 + σ²/N` and its one-response wobble
  `12 B²/N`;
* §3 the recursively grown tree: at every node the split coordinate is the
  argmax of the *empirical* score, so the tree depends on the responses; if two
  response vectors induce the same choices at all reachable cells then the two
  trees are **literally equal**, which is why the geometric remainders `δ` and
  `m` of the H2.1 machinery are exactly `0`;
* §4 Target 4: the H_SBV bound
  `H_SBV ≤ 4 (2 J_D exp(−k_D γ_D²/(1152 B⁴)))²`.

Everything is finite and exact; the only analytic input is the finite-product
McDiarmid inequality already proved in `BRTC.CART.FiniteMcDiarmid`.
-/

namespace BRTC.CART.RML

open Finset
open BRTC.CART
open BRTC.CART.SBVExact
open BRTC.CART.FiniteGrid

/-! ## 1.  Dyadic cells of the balanced design -/

section Cells

variable {p M : ℕ}

/-- A node of the tree is a dyadic cell: a shape `r` (number of midpoint splits
already performed in each coordinate) together with a reference point `o`
fixing the pinned bits. -/
abbrev Cell (p M : ℕ) := (Fin p → ℕ) × (BitIdx p M → Bool)

/-- The dyadic cell of shape `r` through the reference point `o`. -/
def inCell (r : Fin p → ℕ) (o : BitIdx p M → Bool) (x : BitIdx p M → Bool) : Prop :=
  ∀ q : BitIdx p M, (q.2 : ℕ) < r q.1 → x q = o q

instance (r : Fin p → ℕ) (o : BitIdx p M → Bool) : DecidablePred (inCell r o) := by
  unfold inCell; infer_instance

/-- The design points lying in the cell. -/
def cellPts (r : Fin p → ℕ) (o : BitIdx p M → Bool) : Finset (BitIdx p M → Bool) :=
  univ.filter (inCell r o)

/-- The number of free (unpinned) bits of a cell. -/
def freeCount (p M : ℕ) (r : Fin p → ℕ) : ℕ :=
  ∑ q : BitIdx p M, if (q.2 : ℕ) < r q.1 then 0 else 1

lemma cellPts_eq_piFinset (r : Fin p → ℕ) (o : BitIdx p M → Bool) :
    cellPts r o
      = Fintype.piFinset (fun q => if (q.2 : ℕ) < r q.1 then {o q} else univ) := by
  ext x
  simp only [cellPts, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h q
    by_cases hq : (q.2 : ℕ) < r q.1
    · simp [hq, h q hq]
    · simp [hq]
  · intro h q hq
    have := h q
    simp [hq] at this
    exact this

/-- **Exact balance.**  A dyadic cell of shape `r` contains exactly
`2^(free bits)` design points. -/
lemma card_cellPts (r : Fin p → ℕ) (o : BitIdx p M → Bool) :
    (cellPts r o).card = 2 ^ freeCount p M r := by
  rw [cellPts_eq_piFinset, Fintype.card_piFinset, freeCount]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : (q.2 : ℕ) < r q.1 <;> simp [hq]

lemma freeCount_eq (r : Fin p → ℕ) (hr : ∀ j, r j ≤ M) :
    freeCount p M r = p * M - ∑ j, r j := by
  have hinner : ∀ i : Fin p, (∑ d : Fin M, if (d : ℕ) < r i then 0 else 1) = M - r i := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun d => if d < r i then 0 else 1)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    have : (Finset.range M).filter (fun d => ¬ d < r i) = Finset.Ico (r i) M := by
      ext d; simp [Finset.mem_Ico, Finset.mem_range]; omega
    rw [this, Nat.card_Ico]
  rw [freeCount, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  have h2 : ∑ i : Fin p, (M - r i) = ∑ _i : Fin p, M - ∑ i : Fin p, r i := by
    rw [eq_comm, Nat.sub_eq_iff_eq_add]
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by have := hr i; omega
    · exact Finset.sum_le_sum fun i _ => hr i
  rw [h2]
  simp

/-- The uniform law on a cell is the normalized counting measure on its design
points: the design is exactly balanced. -/
lemma prod_cellLaw (r : Fin p → ℕ) (o x : BitIdx p M → Bool) :
    (∏ q, cellLaw r o q (x q))
      = if inCell r o x then ((1:ℝ)/2) ^ freeCount p M r else 0 := by
  by_cases hx : inCell r o x
  · rw [if_pos hx, freeCount, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hq : (q.2 : ℕ) < r q.1
    · simp [cellLaw, hq, hx q hq]
    · simp [cellLaw, hq]
  · rw [if_neg hx]
    unfold inCell at hx
    push_neg at hx
    obtain ⟨q, hq, hne⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    simp [cellLaw, hq, hne]

lemma prodExp_cellLaw (r : Fin p → ℕ) (o : BitIdx p M → Bool)
    (f : (BitIdx p M → Bool) → ℝ) :
    prodExp (cellLaw r o) f = (∑ x ∈ cellPts r o, f x) / (2 ^ freeCount p M r) := by
  rw [prodExp]
  rw [Finset.sum_congr rfl (fun x _ => by rw [prod_cellLaw] :
    ∀ x ∈ (univ : Finset (BitIdx p M → Bool)), (∏ q, cellLaw r o q (x q)) * f x
      = (if inCell r o x then ((1:ℝ)/2) ^ freeCount p M r else 0) * f x)]
  rw [cellPts, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun x _ => by
    by_cases h : inCell r o x <;> simp [h] :
    ∀ x ∈ (univ : Finset (BitIdx p M → Bool)),
      (if inCell r o x then ((1:ℝ)/2) ^ freeCount p M r else 0) * f x
        = ((1:ℝ)/2) ^ freeCount p M r * (if inCell r o x then f x else 0))]
  rw [← Finset.mul_sum, eq_div_iff (by positivity : (2:ℝ)^freeCount p M r ≠ 0),
    mul_comm ((1/2:ℝ)^_) _, mul_assoc, ← mul_pow]
  norm_num

/-- The sum of `f` over a cell equals the cell mean times the cell count. -/
lemma sum_cellPts_eq (r : Fin p → ℕ) (o : BitIdx p M → Bool)
    (f : (BitIdx p M → Bool) → ℝ) :
    ∑ x ∈ cellPts r o, f x = (2 ^ freeCount p M r : ℝ) * prodExp (cellLaw r o) f := by
  rw [prodExp_cellLaw, mul_div_cancel₀]
  positivity

/-! ### Children -/

/-- The shape of the child cell. -/
def childShape (r : Fin p → ℕ) (j : Fin p) : Fin p → ℕ := Function.update r j (r j + 1)

/-- The reference point of the child cell (the bit split on is pinned to
`side`).  Outside the meaningful range `r j < M` the definition is inert. -/
def childRef (r : Fin p → ℕ) (o : BitIdx p M → Bool) (j : Fin p) (side : Bool) :
    BitIdx p M → Bool :=
  if h : r j < M then Function.update o (j, (⟨r j, h⟩ : Fin M)) side else o

/-- The child cell of `v` under the midpoint split of coordinate `j`. -/
def childOf (v : Cell p M) (j : Fin p) (side : Bool) : Cell p M :=
  (childShape v.1 j, childRef v.1 v.2 j side)

/-- The bit of `x` that the midpoint split of coordinate `j` at `v` reads. -/
def sideBit (v : Cell p M) (j : Fin p) (x : BitIdx p M → Bool) : Bool :=
  if h : v.1 j < M then x (j, (⟨v.1 j, h⟩ : Fin M)) else false

lemma sum_childShape (r : Fin p → ℕ) (j : Fin p) :
    ∑ i, childShape r j i = (∑ i, r i) + 1 := by
  unfold childShape
  rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
  have hsplit : ∑ i, r i = r j + ∑ i ∈ univ \ {j}, r i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {j}), Finset.sum_singleton]
    omega
  omega

/-- Membership in a child cell: the parent cell, cut by the value of the split
bit. -/
lemma mem_childOf (v : Cell p M) (j : Fin p) (hj : v.1 j < M) (side : Bool)
    (x : BitIdx p M → Bool) :
    inCell (childOf v j side).1 (childOf v j side).2 x
      ↔ (inCell v.1 v.2 x ∧ sideBit v j x = side) := by
  classical
  set q₀ : BitIdx p M := (j, (⟨v.1 j, hj⟩ : Fin M)) with hq₀
  have href : (childOf v j side).2 = Function.update v.2 q₀ side := by
    simp [childOf, childRef, hj, hq₀]
  have hshape : (childOf v j side).1 = Function.update v.1 j (v.1 j + 1) := rfl
  have hside : sideBit v j x = x q₀ := by simp [sideBit, hj, hq₀]
  constructor
  · intro h
    constructor
    · intro q hq
      have hqne : q ≠ q₀ := by
        intro hcon
        rw [hcon, hq₀] at hq
        simp at hq
      have h1 : (q.2 : ℕ) < (childOf v j side).1 q.1 := by
        rw [hshape]
        by_cases hqj : q.1 = j
        · rw [hqj]; simp; rw [hqj] at hq; omega
        · rw [Function.update_of_ne hqj]; exact hq
      have := h q h1
      rw [href, Function.update_of_ne hqne] at this
      exact this
    · rw [hside]
      have h1 : ((q₀.2 : ℕ)) < (childOf v j side).1 q₀.1 := by
        rw [hshape, hq₀]; simp
      have := h q₀ h1
      rwa [href, Function.update_self] at this
  · rintro ⟨h1, h2⟩ q hq
    rw [hshape] at hq
    by_cases hqne : q = q₀
    · rw [hqne, href, Function.update_self, ← h2, hside]
    · rw [href, Function.update_of_ne hqne]
      refine h1 q ?_
      by_cases hqj : q.1 = j
      · rw [hqj] at hq ⊢
        simp at hq
        rcases Nat.lt_or_ge (q.2 : ℕ) (v.1 j) with h | h
        · exact h
        · exfalso
          refine hqne ?_
          have hval : (q.2 : ℕ) = v.1 j := by omega
          rw [hq₀]
          exact Prod.ext hqj (Fin.ext hval)
      · rw [Function.update_of_ne hqj] at hq; exact hq

lemma childShape_le (r : Fin p → ℕ) (j : Fin p) (hr : ∀ i, r i ≤ M) (hj : r j < M) :
    ∀ i, childShape r j i ≤ M := by
  intro i
  unfold childShape
  by_cases h : i = j
  · subst h; simp; omega
  · rw [Function.update_of_ne h]; exact hr i

lemma freeCount_childShape (r : Fin p → ℕ) (j : Fin p) (hr : ∀ i, r i ≤ M) (hj : r j < M) :
    freeCount p M (childShape r j) + 1 = freeCount p M r := by
  have h1 := freeCount_eq r hr
  have h2 := freeCount_eq (childShape r j) (childShape_le r j hr hj)
  have h3 := sum_childShape r j
  have h4 : ∑ i, r i < p * M := by
    have hlt : ∑ i, r i < ∑ _i : Fin p, M := by
      refine Finset.sum_lt_sum (fun i _ => hr i) ⟨j, Finset.mem_univ j, hj⟩
    simpa [Finset.sum_const, mul_comm] using hlt
  omega

end Cells

/-! ## 2.  The sample, the empirical score and its exact response expectation -/

section Sample

variable {p M n : ℕ}

/-- The observed response of design point `i` under noise signs `y`. -/
noncomputable def obsVal (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (y : Fin n → Bool) (i : Fin n) : ℝ :=
  regFun θ M (e i) + noiseVal σ (y i)

/-- The observations falling in a cell. -/
def cellIdx (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) : Finset (Fin n) :=
  univ.filter (fun i => inCell v.1 v.2 (e i))

@[simp] lemma mem_cellIdx (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (i : Fin n) :
    i ∈ cellIdx e v ↔ inCell v.1 v.2 (e i) := by simp [cellIdx]

lemma card_cellIdx (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) :
    (cellIdx e v).card = 2 ^ freeCount p M v.1 := by
  rw [← card_cellPts v.1 v.2]
  exact Finset.card_equiv e (fun i => by simp [cellIdx, cellPts])

lemma sum_cellIdx (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M)
    (f : (BitIdx p M → Bool) → ℝ) :
    ∑ i ∈ cellIdx e v, f (e i) = ∑ x ∈ cellPts v.1 v.2, f x :=
  Finset.sum_equiv e (fun i => by simp [cellIdx, cellPts]) (fun i _ => rfl)

/-- The empirical normalized CART gain of the midpoint split of coordinate `j`
at the cell `v`. -/
noncomputable def nodeScore (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p) (y : Fin n → Bool) : ℝ :=
  cartGainFromSums
    ((cellIdx e (childOf v j false)).card : ℝ)
    ((cellIdx e (childOf v j true)).card : ℝ)
    ((cellIdx e v).card : ℝ)
    (∑ i ∈ cellIdx e (childOf v j false), obsVal θ M σ e y i)
    (∑ i ∈ cellIdx e (childOf v j true), obsVal θ M σ e y i)

/-! ### Children of a cell in the sample -/

lemma card_childOf (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p) (side : Bool) :
    (cellIdx e (childOf v j side)).card = 2 ^ freeCount p M (childShape v.1 j) :=
  card_cellIdx e _

/-- **Exact balance of the two children.**  A midpoint split halves the node. -/
lemma card_cell_eq_two_mul (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hr : ∀ i, v.1 i ≤ M) (hj : v.1 j < M) (side : Bool) :
    (cellIdx e v).card = 2 * (cellIdx e (childOf v j side)).card := by
  rw [card_cellIdx, card_childOf, ← freeCount_childShape v.1 j hr hj]; ring

lemma child_subset (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hj : v.1 j < M) (side : Bool) :
    cellIdx e (childOf v j side) ⊆ cellIdx e v := by
  intro i hi
  rw [mem_cellIdx] at hi ⊢
  exact ((mem_childOf v j hj side (e i)).mp hi).1

lemma child_disjoint (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hj : v.1 j < M) :
    Disjoint (cellIdx e (childOf v j false)) (cellIdx e (childOf v j true)) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_cellIdx] at h1 h2
  have e1 := ((mem_childOf v j hj false (e i)).mp h1).2
  have e2 := ((mem_childOf v j hj true (e i)).mp h2).2
  rw [e1] at e2; exact Bool.noConfusion e2

lemma child_union (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hj : v.1 j < M) :
    cellIdx e v = cellIdx e (childOf v j false) ∪ cellIdx e (childOf v j true) := by
  ext i
  simp only [Finset.mem_union, mem_cellIdx]
  constructor
  · intro h
    cases hs : sideBit v j (e i) with
    | false => exact Or.inl ((mem_childOf v j hj false (e i)).mpr ⟨h, hs⟩)
    | true => exact Or.inr ((mem_childOf v j hj true (e i)).mpr ⟨h, hs⟩)
  · rintro (h | h)
    · exact ((mem_childOf v j hj false (e i)).mp h).1
    · exact ((mem_childOf v j hj true (e i)).mp h).1

/-! ### One-response wobble -/

lemma abs_mean_le {S : Finset (Fin n)} (f : Fin n → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i, |f i| ≤ B) : |(∑ i ∈ S, f i) / (S.card : ℝ)| ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hB0
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  rw [abs_div, abs_of_nonneg (le_of_lt hpos), div_le_iff₀ hpos]
  calc |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hB i
    _ = B * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma obsVal_update_of_ne (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (y : Fin n → Bool) (i : Fin n) (r : Bool) {i' : Fin n} (h : i' ≠ i) :
    obsVal θ M σ e (Function.update y i r) i' = obsVal θ M σ e y i' := by
  simp [obsVal, Function.update_of_ne h]

lemma sum_obsVal_update_mem (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (y : Fin n → Bool) (i : Fin n) (r : Bool) {S : Finset (Fin n)} (hi : i ∈ S) :
    ∑ i' ∈ S, obsVal θ M σ e (Function.update y i r) i'
      = (∑ i' ∈ S, obsVal θ M σ e y i')
        + (obsVal θ M σ e (Function.update y i r) i - obsVal θ M σ e y i) := by
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have hrest : ∑ i' ∈ S.erase i, obsVal θ M σ e (Function.update y i r) i'
      = ∑ i' ∈ S.erase i, obsVal θ M σ e y i' :=
    Finset.sum_congr rfl fun i' hi' =>
      obsVal_update_of_ne θ σ e y i r (Finset.ne_of_mem_erase hi')
  rw [hrest]; ring

lemma sum_obsVal_update_not_mem (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (y : Fin n → Bool) (i : Fin n) (r : Bool) {S : Finset (Fin n)} (hi : i ∉ S) :
    ∑ i' ∈ S, obsVal θ M σ e (Function.update y i r) i'
      = ∑ i' ∈ S, obsVal θ M σ e y i' :=
  Finset.sum_congr rfl fun i' hi' =>
    obsVal_update_of_ne θ σ e y i r (by rintro rfl; exact hi hi')

/-- **One-response wobble of the empirical node score.**  Changing a single
response moves the empirical CART score of a node of size `N` by at most
`12 B²/N`, and not at all if the response does not belong to the node. -/
lemma nodeScore_wobble_le (θ : Fin p → ℝ) (σ B : ℝ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hr : ∀ i, v.1 i ≤ M) (hj : v.1 j < M) (hB0 : 0 ≤ B)
    (hB : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (y : Fin n → Bool) (i : Fin n) (r : Bool) :
    |nodeScore θ M σ e v j y - nodeScore θ M σ e v j (Function.update y i r)|
      ≤ if i ∈ cellIdx e v then 12 * B ^ 2 / ((cellIdx e v).card : ℝ) else 0 := by
  classical
  set L := cellIdx e (childOf v j false) with hLdef
  set R := cellIdx e (childOf v j true) with hRdef
  set V := cellIdx e v with hVdef
  have hLR : L.card = R.card := by rw [hLdef, hRdef, card_childOf, card_childOf]
  have hVL : V.card = 2 * L.card := card_cell_eq_two_mul e v j hr hj false
  have hLpos : 0 < L.card := by
    rw [hLdef, card_childOf]; exact Nat.two_pow_pos _
  set nL := (L.card : ℝ) with hnL
  set nR := (R.card : ℝ) with hnR
  set N := (V.card : ℝ) with hN
  have hnLR : nL = nR := by rw [hnL, hnR, hLR]
  have hnL1 : (1:ℝ) ≤ nL := by rw [hnL]; exact_mod_cast hLpos
  have hnL0 : (0:ℝ) < nL := lt_of_lt_of_le zero_lt_one hnL1
  have hNeq : N = 2 * nL := by rw [hN, hnL]; exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hVL
  have hN0 : (0:ℝ) < N := by rw [hNeq]; linarith
  have hnR0 : (0:ℝ) < nR := by rw [← hnLR]; exact hnL0
  have hnRle : nR ≤ N := by rw [← hnLR, hNeq]; linarith
  set sumL := ∑ i' ∈ L, obsVal θ M σ e y i' with hsumL
  set sumR := ∑ i' ∈ R, obsVal θ M σ e y i' with hsumR
  have hmean : |sumL / nL - sumR / nR| ≤ 2 * B := by
    have h1 := abs_le.mp (abs_mean_le (S := L) (obsVal θ M σ e y) B hB0 (hB y))
    have h2 := abs_le.mp (abs_mean_le (S := R) (obsVal θ M σ e y) B hB0 (hB y))
    rw [abs_le]; constructor <;> [linarith [h1.1, h2.2]; linarith [h1.2, h2.1]]
  set Δ := obsVal θ M σ e (Function.update y i r) i - obsVal θ M σ e y i with hΔdef
  have hΔ : |Δ| ≤ 2 * B := by
    have h1 := abs_le.mp (hB (Function.update y i r) i)
    have h2 := abs_le.mp (hB y i)
    rw [hΔdef, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hscore : nodeScore θ M σ e v j y = cartGainFromSums nL nR N sumL sumR := rfl
  by_cases hiV : i ∈ V
  · rw [if_pos hiV]
    have hiLR : i ∈ L ∨ i ∈ R := by
      rw [hVdef, child_union e v j hj] at hiV
      simpa [hLdef, hRdef] using hiV
    rcases hiLR with hiL | hiR
    · have hiR' : i ∉ R := Finset.disjoint_left.mp (child_disjoint e v j hj) hiL
      have hup : nodeScore θ M σ e v j (Function.update y i r)
          = cartGainFromSums nL nR N (sumL + Δ) sumR := by
        rw [nodeScore, ← hLdef, ← hRdef, ← hVdef, sum_obsVal_update_mem θ σ e y i r hiL,
          sum_obsVal_update_not_mem θ σ e y i r hiR']
      rw [hscore, hup, abs_sub_comm]
      exact cartGain_left_wobble_le nL nR N sumL sumR Δ B hnL1 hnR0 hN0 hnRle hB0 hmean hΔ
    · have hiL' : i ∉ L := fun h => (Finset.disjoint_left.mp (child_disjoint e v j hj) h) hiR
      have hnR1 : (1:ℝ) ≤ nR := by rw [← hnLR]; exact hnL1
      have hnLle : nL ≤ N := by rw [hNeq]; linarith
      have hup : nodeScore θ M σ e v j (Function.update y i r)
          = cartGainFromSums nL nR N sumL (sumR + Δ) := by
        rw [nodeScore, ← hLdef, ← hRdef, ← hVdef, sum_obsVal_update_mem θ σ e y i r hiR,
          sum_obsVal_update_not_mem θ σ e y i r hiL']
      rw [hscore, hup, abs_sub_comm]
      exact cartGain_right_wobble_le nL nR N sumL sumR Δ B hnL0 hnR1 hN0 hnLle hB0 hmean hΔ
  · rw [if_neg hiV]
    have hiL' : i ∉ L := fun h => hiV (child_subset e v j hj false h)
    have hiR' : i ∉ R := fun h => hiV (child_subset e v j hj true h)
    have hup : nodeScore θ M σ e v j (Function.update y i r)
        = cartGainFromSums nL nR N sumL sumR := by
      rw [nodeScore, ← hLdef, ← hRdef, ← hVdef, sum_obsVal_update_not_mem θ σ e y i r hiL',
        sum_obsVal_update_not_mem θ σ e y i r hiR']
    rw [hscore, hup, sub_self, abs_zero]

/-! ### Exact response expectation of the empirical score -/

/-- The Rademacher response law: each response sign is an independent fair coin. -/
noncomputable def rademacherLaw (n : ℕ) : Fin n → Bool → ℝ := fun _ _ => 1/2

lemma rademacherLaw_total (i : Fin n) : ∑ b : Bool, rademacherLaw n i b = 1 := by
  simp [rademacherLaw]

lemma rademacherLaw_nonneg (i : Fin n) (b : Bool) : 0 ≤ rademacherLaw n i b := by
  simp [rademacherLaw]

lemma rademacher_coord_mean (m σ : ℝ) (i : Fin n) :
    ∑ b : Bool, rademacherLaw n i b * (m + noiseVal σ b) = m := by
  simp [rademacherLaw, noiseVal]; ring

lemma rademacher_coord_var (m σ : ℝ) (i : Fin n) :
    (∑ b : Bool, rademacherLaw n i b * (m + noiseVal σ b) ^ 2)
      - (∑ b : Bool, rademacherLaw n i b * (m + noiseVal σ b)) ^ 2 = σ ^ 2 := by
  simp [rademacherLaw, noiseVal]; ring

/-- The `±1` contrast vector of the midpoint split of coordinate `j` at `v`. -/
noncomputable def contrast (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p) :
    Fin n → ℝ :=
  fun i => (if i ∈ cellIdx e (childOf v j false) then (1:ℝ) else 0)
         - (if i ∈ cellIdx e (childOf v j true) then (1:ℝ) else 0)

lemma sum_indicator_mul (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i, (if i ∈ S then (1:ℝ) else 0) * f i = ∑ i ∈ S, f i := by
  rw [Finset.sum_congr rfl (fun i _ => by split <;> simp :
    ∀ i ∈ (univ : Finset (Fin n)), (if i ∈ S then (1:ℝ) else 0) * f i = if i ∈ S then f i else 0)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma sum_contrast_mul (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (f : Fin n → ℝ) :
    ∑ i, contrast e v j i * f i
      = (∑ i ∈ cellIdx e (childOf v j false), f i)
        - ∑ i ∈ cellIdx e (childOf v j true), f i := by
  simp only [contrast, sub_mul]
  rw [Finset.sum_sub_distrib, sum_indicator_mul, sum_indicator_mul]

lemma contrast_sq (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hj : v.1 j < M) (i : Fin n) :
    (contrast e v j i) ^ 2 = if i ∈ cellIdx e v then (1:ℝ) else 0 := by
  classical
  have hdisj := child_disjoint e v j hj
  by_cases h1 : i ∈ cellIdx e (childOf v j false)
  · have h2 : i ∉ cellIdx e (childOf v j true) := Finset.disjoint_left.mp hdisj h1
    have h3 : i ∈ cellIdx e v := child_subset e v j hj false h1
    simp [contrast, h1, h2, h3]
  · by_cases h2 : i ∈ cellIdx e (childOf v j true)
    · have h3 : i ∈ cellIdx e v := child_subset e v j hj true h2
      simp [contrast, h1, h2, h3]
    · have h3 : i ∉ cellIdx e v := by rw [child_union e v j hj]; simp [h1, h2]
      simp [contrast, h1, h2, h3]

lemma sum_contrast_sq (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M) (j : Fin p)
    (hj : v.1 j < M) :
    ∑ i, (contrast e v j i) ^ 2 = ((cellIdx e v).card : ℝ) := by
  rw [Finset.sum_congr rfl (fun i _ => contrast_sq e v j hj i), Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma cellLaw_childOf (v : Cell p M) (j : Fin p) (hj : v.1 j < M) (side : Bool) :
    cellLaw (childOf v j side).1 (childOf v j side).2
      = cellLaw (Function.update v.1 j (v.1 j + 1))
          (Function.update v.2 (j, (⟨v.1 j, hj⟩ : Fin M)) side) := by
  simp [childOf, childRef, childShape, hj]

lemma sum_regFun_child (θ : Fin p → ℝ) (e : Fin n ≃ (BitIdx p M → Bool)) (v : Cell p M)
    (j : Fin p) (hj : v.1 j < M) (side : Bool) :
    ∑ i ∈ cellIdx e (childOf v j side), regFun θ M (e i)
      = (2 ^ freeCount p M (childShape v.1 j) : ℝ) * childMean θ M v.1 v.2 j hj side := by
  rw [sum_cellIdx e (childOf v j side) (regFun θ M), sum_cellPts_eq]
  have h : prodExp (cellLaw (childOf v j side).1 (childOf v j side).2) (regFun θ M)
      = childMean θ M v.1 v.2 j hj side := by
    rw [cellLaw_childOf v j hj side]; rfl
  rw [h]; rfl

/-- The empirical node score of a midpoint split is the normalized squared
contrast between the two (equally sized) children. -/
lemma nodeScore_eq_contrast_sq (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (j : Fin p) (hr : ∀ i, v.1 i ≤ M) (hj : v.1 j < M) (y : Fin n → Bool) :
    nodeScore θ M σ e v j y
      = (∑ i, contrast e v j i * obsVal θ M σ e y i) ^ 2 / ((cellIdx e v).card : ℝ) ^ 2 := by
  have hcard : ((cellIdx e v).card : ℝ) = 2 * ((cellIdx e (childOf v j false)).card : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (card_cell_eq_two_mul e v j hr hj false)
  have hLR : (cellIdx e (childOf v j false)).card = (cellIdx e (childOf v j true)).card := by
    rw [card_childOf, card_childOf]
  have hpos : (0:ℝ) < ((cellIdx e (childOf v j false)).card : ℝ) := by
    have h : 0 < (cellIdx e (childOf v j false)).card := by
      rw [card_childOf]; exact Nat.two_pow_pos _
    exact_mod_cast h
  rw [sum_contrast_mul, nodeScore, cartGainFromSums, hcard, hLR]
  rw [hLR] at hpos
  set c := ((cellIdx e (childOf v j true)).card : ℝ)
  field_simp

/-- **Exact response expectation of the empirical node score.**

  `E[ score_j(v) ] = θⱼ² 4^(−rⱼ)/16 + σ²/N_v`.

The population gain of Target 1 appears exactly, plus a noise term `σ²/N_v`
that does **not** depend on the split coordinate `j` and therefore cancels from
every winner–runner-up margin. -/
theorem prodExp_nodeScore (θ : Fin p → ℝ) (σ : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (v : Cell p M) (j : Fin p) (hr : ∀ i, v.1 i ≤ M) (hj : v.1 j < M) :
    prodExp (rademacherLaw n) (nodeScore θ M σ e v j)
      = popGain θ v.1 j + σ ^ 2 / ((cellIdx e v).card : ℝ) := by
  classical
  set nc := (2 ^ freeCount p M (childShape v.1 j) : ℝ) with hnc
  have hncpos : (0:ℝ) < nc := by rw [hnc]; positivity
  have hcardL : ((cellIdx e (childOf v j false)).card : ℝ) = nc := by
    rw [hnc]; exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (card_childOf e v j false)
  have hN : ((cellIdx e v).card : ℝ) = 2 * nc := by
    rw [show ((cellIdx e v).card : ℝ) = 2 * ((cellIdx e (childOf v j false)).card : ℝ) from
      by exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (card_cell_eq_two_mul e v j hr hj false),
      hcardL]
  have hfun : (nodeScore θ M σ e v j)
      = fun y => (1 / ((cellIdx e v).card : ℝ) ^ 2)
          * (∑ i, contrast e v j i * ((fun (i : Fin n) (b : Bool) =>
              regFun θ M (e i) + noiseVal σ b) i (y i))) ^ 2 := by
    funext y
    rw [nodeScore_eq_contrast_sq θ σ e v j hr hj y]
    rw [div_eq_mul_inv, mul_comm]
    simp [obsVal]
  rw [hfun, prodExp_smul, prodExp_linear_sq (rademacherLaw n) rademacherLaw_total
    (contrast e v j) (fun (i : Fin n) (b : Bool) => regFun θ M (e i) + noiseVal σ b)]
  have hmu : ∀ i : Fin n, (∑ b : Bool, rademacherLaw n i b * (regFun θ M (e i) + noiseVal σ b))
      = regFun θ M (e i) := fun i => rademacher_coord_mean _ σ i
  have hvar : ∀ i : Fin n,
      ((∑ b : Bool, rademacherLaw n i b * (regFun θ M (e i) + noiseVal σ b) ^ 2)
        - (∑ b : Bool, rademacherLaw n i b * (regFun θ M (e i) + noiseVal σ b)) ^ 2) = σ ^ 2 :=
    fun i => rademacher_coord_var _ σ i
  rw [Finset.sum_congr rfl (fun i _ => by rw [hmu i] :
      ∀ i ∈ (univ : Finset (Fin n)),
        contrast e v j i * (∑ b : Bool, rademacherLaw n i b * (regFun θ M (e i) + noiseVal σ b))
          = contrast e v j i * regFun θ M (e i)),
    Finset.sum_congr rfl (fun i _ => by rw [hvar i] :
      ∀ i ∈ (univ : Finset (Fin n)),
        (contrast e v j i) ^ 2 * ((∑ b : Bool, rademacherLaw n i b
            * (regFun θ M (e i) + noiseVal σ b) ^ 2)
          - (∑ b : Bool, rademacherLaw n i b * (regFun θ M (e i) + noiseVal σ b)) ^ 2)
          = (contrast e v j i) ^ 2 * σ ^ 2)]
  rw [sum_contrast_mul, sum_regFun_child θ e v j hj false, sum_regFun_child θ e v j hj true,
    ← Finset.sum_mul, sum_contrast_sq e v j hj, hN, ← hnc]
  have hgain : popGain θ v.1 j
      = (1/4) * (childMean θ M v.1 v.2 j hj false - childMean θ M v.1 v.2 j hj true) ^ 2 := by
    rw [← midpoint_population_gain_eq_popGain θ M v.1 v.2 j hj]; rfl
  rw [hgain]
  field_simp
  ring

end Sample

/-! ## 3.  The recursively grown, response-dependent tree

The split coordinate at a node is the argmax of the **empirical** score, so the
tree genuinely depends on the responses.  The key structural fact
(`route_congr`) is that if two response vectors induce the same choice at every
*reachable* node then the two trees are literally the same function.  This is
why the geometric remainders `δ` and `m` of the H2.1 machinery are exactly `0`
on the global score-concentration event: there is no residual region at all,
not merely a small one. -/

section Tree

variable {p M : ℕ}

/-- Canonical reference point: every *unpinned* bit is `false`.  Restricting to
canonical references removes the redundancy in the description of a dyadic cell
and is what makes the inspected node family small. -/
def IsCanon (r : Fin p → ℕ) (o : BitIdx p M → Bool) : Prop :=
  ∀ q : BitIdx p M, ¬ ((q.2 : ℕ) < r q.1) → o q = false

instance (r : Fin p → ℕ) : DecidablePred (IsCanon (M := M) r) := by
  unfold IsCanon; infer_instance

def canonSet (p M : ℕ) (r : Fin p → ℕ) : Finset (BitIdx p M → Bool) :=
  univ.filter (fun o => IsCanon r o)

/-- The number of pinned bits of a cell of shape `r`. -/
def pinCount (p M : ℕ) (r : Fin p → ℕ) : ℕ :=
  ∑ q : BitIdx p M, if (q.2 : ℕ) < r q.1 then 1 else 0

lemma pinCount_le (r : Fin p → ℕ) : pinCount p M r ≤ ∑ i, r i := by
  rw [pinCount, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun d => if d < r i then 1 else 0), ← Finset.card_filter]
  calc ((Finset.range M).filter (fun d => d < r i)).card
      ≤ (Finset.range (r i)).card := by
        refine Finset.card_le_card ?_
        intro d hd
        rw [Finset.mem_filter] at hd
        exact Finset.mem_range.mpr hd.2
    _ = r i := Finset.card_range _

lemma card_canonSet (r : Fin p → ℕ) : (canonSet p M r).card = 2 ^ pinCount p M r := by
  have hset : canonSet p M r
      = Fintype.piFinset (fun q : BitIdx p M => if (q.2 : ℕ) < r q.1 then univ else {false}) := by
    ext o
    simp only [canonSet, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      IsCanon]
    constructor
    · intro h q
      by_cases hq : (q.2 : ℕ) < r q.1
      · simp [hq]
      · simp [hq, h q hq]
    · intro h q hq
      have hh := h q
      simp [hq] at hh
      exact hh
  rw [hset, Fintype.card_piFinset, pinCount, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : (q.2 : ℕ) < r q.1 <;> simp [hq]

/-- The shapes reachable in fewer than `D` midpoint splits. -/
def rSet (p D : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset (fun _ : Fin p => Finset.range D)).filter (fun r => ∑ i, r i < D)

lemma mem_rSet {D : ℕ} (r : Fin p → ℕ) : r ∈ rSet p D ↔ ∑ i, r i < D := by
  simp only [rSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h

lemma card_rSet_le (D : ℕ) : (rSet p D).card ≤ D ^ p := by
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Fintype.card_piFinset]
  simp

/-- The internal nodes of a depth-`D` tree: canonical dyadic cells with fewer
than `D` splits performed. -/
def nodeSet (p M D : ℕ) : Finset (Cell p M) :=
  (rSet p D).biUnion (fun r => (canonSet p M r).image (fun o => ((r, o) : Cell p M)))

lemma mem_nodeSet {D : ℕ} (v : Cell p M) :
    v ∈ nodeSet p M D ↔ ((∑ i, v.1 i < D) ∧ IsCanon v.1 v.2) := by
  simp only [nodeSet, Finset.mem_biUnion, Finset.mem_image, mem_rSet, canonSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, o, ho, heq⟩; rw [← heq]; exact ⟨hr, ho⟩
  · rintro ⟨h1, h2⟩; exact ⟨v.1, h1, v.2, h2, rfl⟩

/-- **The honest inspected-node count.**  There are at most `Dᵖ 2^D` reachable
nodes, hence at most `p Dᵖ 2^D` inspected (node, split) pairs.  (The naive count
`p(2^D − 1)` counts the nodes of *one* tree; a response-dependent union bound
must cover every node reachable under *some* response vector.) -/
lemma card_nodeSet_le (D : ℕ) : (nodeSet p M D).card ≤ D ^ p * 2 ^ D := by
  refine le_trans (Finset.card_biUnion_le) ?_
  calc ∑ r ∈ rSet p D, ((canonSet p M r).image (fun o => ((r, o) : Cell p M))).card
      ≤ ∑ _r ∈ rSet p D, 2 ^ D := by
        refine Finset.sum_le_sum fun r hr => ?_
        refine le_trans (Finset.card_image_le) ?_
        rw [card_canonSet]
        exact Nat.pow_le_pow_right (by norm_num)
          (le_trans (pinCount_le r) (le_of_lt ((mem_rSet r).mp hr)))
    _ = (rSet p D).card * 2 ^ D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ D ^ p * 2 ^ D := Nat.mul_le_mul_right _ (card_rSet_le D)

/-- Deterministic tie-breaking: among the maximizers, take the least index. -/
noncomputable def argmaxLeast [NeZero p] (f : Fin p → ℝ) : Fin p :=
  (univ.filter (fun j => ∀ i, f i ≤ f j)).min' (by
    classical
    have hne : (univ : Finset (Fin p)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩, Finset.mem_univ _⟩
    obtain ⟨jstar, -, hmax⟩ := Finset.exists_max_image univ f hne
    exact ⟨jstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i => hmax i (Finset.mem_univ _)⟩⟩)

lemma argmaxLeast_max [NeZero p] (f : Fin p → ℝ) (i : Fin p) : f i ≤ f (argmaxLeast f) := by
  classical
  have hmem := Finset.min'_mem (univ.filter (fun j => ∀ i, f i ≤ f j)) (by
    have hne : (univ : Finset (Fin p)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩, Finset.mem_univ _⟩
    obtain ⟨jstar, -, hmax⟩ := Finset.exists_max_image univ f hne
    exact ⟨jstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i => hmax i (Finset.mem_univ _)⟩⟩)
  rw [Finset.mem_filter] at hmem
  exact hmem.2 i

/-- The root cell. -/
def rootCell (p M : ℕ) : Cell p M := (fun _ => 0, fun _ => false)

lemma isCanon_rootCell : IsCanon (rootCell p M).1 (rootCell p M).2 := fun _ _ => rfl

lemma sum_rootCell : ∑ i, (rootCell p M).1 i = 0 := by simp [rootCell]

/-- Recursive routing: follow the chosen midpoint splits for `d` more levels. -/
def route (ch : Cell p M → Fin p) : ℕ → Cell p M → (BitIdx p M → Bool) → Cell p M
  | 0, v, _ => v
  | (d+1), v, x => route ch d (childOf v (ch v) (sideBit v (ch v) x)) x

lemma isCanon_childOf (v : Cell p M) (j : Fin p) (hj : v.1 j < M) (side : Bool)
    (hc : IsCanon v.1 v.2) : IsCanon (childOf v j side).1 (childOf v j side).2 := by
  classical
  intro q hq
  have hshape : (childOf v j side).1 = Function.update v.1 j (v.1 j + 1) := rfl
  have href : (childOf v j side).2 = Function.update v.2 (j, (⟨v.1 j, hj⟩ : Fin M)) side := by
    simp [childOf, childRef, hj]
  rw [hshape] at hq
  have hqne : q ≠ (j, (⟨v.1 j, hj⟩ : Fin M)) := by rintro rfl; simp at hq
  rw [href, Function.update_of_ne hqne]
  refine hc q ?_
  by_cases hqj : q.1 = j
  · rw [hqj] at hq ⊢; simp at hq; omega
  · rw [Function.update_of_ne hqj] at hq; exact hq

lemma coord_le_sum (r : Fin p → ℕ) (j : Fin p) : r j ≤ ∑ i, r i :=
  Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- **Response stability of the recursively grown tree, derived.**  If two
response vectors induce the same split choice at every reachable node, the two
trees are *literally the same function*.  Nothing is assumed: this is a
consequence of the recursive construction. -/
lemma route_congr (ch ch' : Cell p M → Fin p) (D : ℕ) (hDM : D ≤ M)
    (h : ∀ v ∈ nodeSet p M D, ch v = ch' v) (x : BitIdx p M → Bool) :
    ∀ (d : ℕ) (v : Cell p M), (∑ i, v.1 i) + d = D → IsCanon v.1 v.2 →
      route ch d v x = route ch' d v x := by
  intro d
  induction d with
  | zero => intro v _ _; rfl
  | succ d ih =>
    intro v hsum hc
    have hlt : ∑ i, v.1 i < D := by omega
    have hchv : ch v = ch' v := h v ((mem_nodeSet v).mpr ⟨hlt, hc⟩)
    have hjM : v.1 (ch v) < M :=
      lt_of_le_of_lt (coord_le_sum v.1 (ch v)) (lt_of_lt_of_le hlt hDM)
    show route ch d (childOf v (ch v) (sideBit v (ch v) x)) x
        = route ch' d (childOf v (ch' v) (sideBit v (ch' v) x)) x
    rw [← hchv]
    refine ih _ ?_ (isCanon_childOf v (ch v) hjM _ hc)
    have hs : ∑ i, (childOf v (ch v) (sideBit v (ch v) x)).1 i = (∑ i, v.1 i) + 1 :=
      sum_childShape v.1 (ch v)
    omega

/-- Two trees of depth `D` grown from split rules agreeing on every reachable
node are equal. -/
lemma treeLeaf_congr (ch ch' : Cell p M → Fin p) (D : ℕ) (hDM : D ≤ M)
    (h : ∀ v ∈ nodeSet p M D, ch v = ch' v) (x : BitIdx p M → Bool) :
    route ch D (rootCell p M) x = route ch' D (rootCell p M) x :=
  route_congr ch ch' D hDM h x D (rootCell p M) (by rw [sum_rootCell, Nat.zero_add]) isCanon_rootCell

end Tree

/-! ## 4.  Target 4: the finite-sample H2.1 bound for the learned tree -/

section Assembly

variable {p M D n : ℕ}

lemma nodeSet_shape_le (hDM : D ≤ M) {v : Cell p M} (hv : v ∈ nodeSet p M D) :
    ∀ i, v.1 i ≤ M := by
  intro i
  have h := ((mem_nodeSet v).mp hv).1
  exact le_trans (le_trans (coord_le_sum v.1 i) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h))) hDM

lemma nodeSet_shape_lt (hDM : D ≤ M) {v : Cell p M} (hv : v ∈ nodeSet p M D) (j : Fin p) :
    v.1 j < M := by
  have h := ((mem_nodeSet v).mp hv).1
  exact lt_of_le_of_lt (coord_le_sum v.1 j) (lt_of_lt_of_le h hDM)

/-- **Derived node size.**  Every node of a depth-`D` tree on the exactly
balanced dyadic design contains at least `k_D = n / 2^D` observations. -/
lemma nodeSet_card_ge (hDM : D ≤ M) (ee : Fin n ≃ (BitIdx p M → Bool))
    {v : Cell p M} (hv : v ∈ nodeSet p M D) :
    2 ^ (p * M - D) ≤ (cellIdx ee v).card := by
  rw [card_cellIdx, freeCount_eq v.1 (nodeSet_shape_le hDM hv)]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h := ((mem_nodeSet v).mp hv).1
  omega

lemma sum_ite_sq (S : Finset (Fin n)) (c : ℝ) :
    ∑ i, (if i ∈ S then c else 0) ^ 2 = (S.card : ℝ) * c ^ 2 := by
  rw [Finset.sum_congr rfl (fun i _ => by split <;> simp :
    ∀ i ∈ (univ : Finset (Fin n)), (if i ∈ S then c else 0) ^ 2 = if i ∈ S then c ^ 2 else 0)]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **The response-dependent split rule**: the argmax of the *empirical* score,
with least-index tie-breaking. -/
noncomputable def chosenSplit [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (y : Fin n → Bool) (v : Cell p M) : Fin p :=
  argmaxLeast (fun j => nodeScore θ M σ e v j y)

/-- The population split rule. -/
noncomputable def popSplit [NeZero p] (θ : Fin p → ℝ) (v : Cell p M) : Fin p :=
  argmaxLeast (fun j => popScore θ v.1 j)

/-- The learned depth-`D` CART leaf map. -/
noncomputable def cartLeaf [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (_b : Unit) (y : Fin n → Bool)
    (x : BitIdx p M → Bool) : Cell p M :=
  route (chosenSplit θ M σ e y) D (rootCell p M) x

/-- The uniform query law on the design. -/
noncomputable def uniformX (p M n : ℕ) : (BitIdx p M → Bool) → ℝ := fun _ => (1:ℝ)/(n:ℝ)

/-- The derived node size `k_D = n/2^D`. -/
noncomputable def kD (p M D : ℕ) : ℝ := (2:ℝ) ^ (p * M - D)

/-- The derived depth-uniform population margin `Δ_D`. -/
noncomputable def deltaD (p : ℕ) (κ tmin : ℝ) (D : ℕ) : ℝ :=
  (κ * tmin / 16) * (1/4 : ℝ) ^ (D / p)

/-- The pinned margin `γ_D = Δ_D − 48 B²/k_D`. -/
noncomputable def gammaD (p M D : ℕ) (κ tmin B : ℝ) : ℝ :=
  deltaD p κ tmin D - 48 * B ^ 2 / kD p M D

/-- The inspected-family cardinality `J_D`. -/
def JD (p D : ℕ) : ℕ := p * (D ^ p * 2 ^ D)

/-- **TARGET 4.**  For the recursively grown, genuinely response-dependent
depth-`D` midpoint CART on the exactly balanced dyadic design of resolution `M`
(`n = 2^(pM)` observations, `k_D = 2^(pM−D)` observations per node), with
`|Y| ≤ B` and the derived margin `γ_D = Δ_D − 48B²/k_D > 48B²/k_D`,

  `H_SBV ≤ 4 (2 J_D exp(−k_D γ_D²/(1152 B⁴)))²`,   `J_D = p Dᵖ 2^D`.

The geometric remainders are **exactly zero** (`δ = m = 0`): on the global
score-concentration event the two runs choose the same split at *every*
reachable node, hence — by `treeLeaf_congr` — the two trees are literally the
same function and there is no residual region at all.  Margin, node size and
tree stability are all derived from the primitive linear model; none is
assumed. -/
theorem recursive_midpoint_cart_sbvH2_bound [NeZero p]
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (hDM : D ≤ M) (hB : 0 < B)
    (hobs : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (hκ : 0 ≤ κ) (htmin : ∀ j, tmin ≤ θ j ^ 2)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (hne : (pairSet n).Nonempty)
    (hgrid : 48 * B ^ 2 / kD p M D < gammaD p M D κ tmin B) :
    exactSbvH2 (fun _ : Unit => (1:ℝ)) (fun _ : Unit => rademacherLaw n)
        (connCoord (uniformX p M n) (cartLeaf θ M σ D e) (fun _ i => e i))
        (connCoord (uniformX p M n) (cartLeaf θ M σ D e) (fun _ i => e i)) hne
      ≤ 4 * (2 * ((JD p D : ℕ) : ℝ)
          * Real.exp (-(kD p M D * (gammaD p M D κ tmin B) ^ 2) / (1152 * B ^ 4))) ^ 2 := by
  classical
  rw [JD, gammaD, kD, deltaD] at *
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hn : 0 < n := by
    obtain ⟨q, -⟩ := hne
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) q.1.isLt
  have hcardX : Fintype.card (BitIdx p M → Bool) = n := by
    rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  set k : ℝ := (2:ℝ) ^ (p * M - D) with hkdef
  have hk : 0 < k := by rw [hkdef]; positivity
  set Δ : ℝ := (κ * tmin / 16) * (1/4 : ℝ) ^ (D / p) with hΔdef
  set c : ℝ := 12 * B ^ 2 / k with hcdef
  have hkcard : ∀ {v : Cell p M}, v ∈ nodeSet p M D → k ≤ ((cellIdx e v).card : ℝ) := by
    intro v hv
    have h := nodeSet_card_ge hDM e hv
    have h2 : ((2 ^ (p * M - D) : ℕ) : ℝ) ≤ ((cellIdx e v).card : ℝ) := by exact_mod_cast h
    rw [hkdef]
    push_cast at h2
    exact h2
  refine le_trans (finiteGridCART_exact_sbvH2_bound
      (uniformX p M n) (fun x => by rw [uniformX]; positivity) ?_
      (fun _ : Unit => (1:ℝ)) (fun _ => zero_le_one) (by simp)
      (fun _ : Unit => rademacherLaw n) (fun _ i b => rademacherLaw_nonneg i b)
      (fun _ i => rademacherLaw_total i)
      (fun _ i => e i)
      (cartLeaf θ M σ D e) (cartLeaf θ M σ D e)
      (fun _ => nodeSet p M D) (fun _ _ => (univ : Finset (Fin p)))
      (fun _ => (nodeSet p M D) ×ˢ (univ : Finset (Fin p)))
      (fun _ v hv s hs => Finset.mem_product.mpr ⟨hv, hs⟩)
      ((p * (D ^ p * 2 ^ D) : ℕ) : ℝ) (by positivity) ?_
      (fun _ v j y => nodeScore θ M σ e v j y)
      (fun _ y v => chosenSplit θ M σ e y v)
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ y v _ s _ => argmaxLeast_max (fun j => nodeScore θ M σ e v j y) s)
      (fun _ vs i => if i ∈ cellIdx e vs.1 then 12 * B ^ 2 / ((cellIdx e vs.1).card : ℝ) else 0)
      ?_
      B k hB hk ?_ ?_
      (fun _ v => popSplit θ v) (Δ - 48 * B ^ 2 / k)
      (lt_of_le_of_lt (by positivity) hgrid)
      (fun _ _ _ => Finset.mem_univ _) ?_
      (fun _ _ => False) 0 le_rfl (by intro b i j hij yi yj; simp)
      0 le_rfl ?_ ?_ hne) ?_
  · simp only [uniformX, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul]
    field_simp
  · intro b
    have hcard : ((nodeSet p M D) ×ˢ (univ : Finset (Fin p))).card
        = (nodeSet p M D).card * p := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have h2 : (nodeSet p M D).card * p ≤ p * (D ^ p * 2 ^ D) := by
      calc (nodeSet p M D).card * p ≤ (D ^ p * 2 ^ D) * p :=
            Nat.mul_le_mul_right _ (card_nodeSet_le D)
        _ = p * (D ^ p * 2 ^ D) := by ring
    exact_mod_cast h2
  · intro b vs i
    dsimp only
    split
    · positivity
    · exact le_rfl
  · intro b vs hvs i y r
    rw [Finset.mem_product] at hvs
    exact nodeScore_wobble_le θ σ B e vs.1 vs.2 (nodeSet_shape_le hDM hvs.1)
      (nodeSet_shape_lt hDM hvs.1 vs.2) hB.le hobs y i r
  · intro b vs hvs
    rw [Finset.mem_product] at hvs
    dsimp only
    rw [sum_ite_sq]
    have hkN := hkcard hvs.1
    have hN0 : (0:ℝ) < ((cellIdx e vs.1).card : ℝ) := lt_of_lt_of_le hk hkN
    have hrw : ((cellIdx e vs.1).card : ℝ) * (12 * B ^ 2 / ((cellIdx e vs.1).card : ℝ)) ^ 2
        = 144 * B ^ 4 / ((cellIdx e vs.1).card : ℝ) := by field_simp; ring
    rw [hrw]
    gcongr
  · intro b i j hij yi yj v hv s _ hs
    have hrle := nodeSet_shape_le hDM hv
    have hDsum : ∑ i, v.1 i ≤ D := le_of_lt ((mem_nodeSet v).mp hv).1
    have hmax : ∀ j', popScore θ v.1 j' ≤ popScore θ v.1 (popSplit θ v) :=
      fun j' => argmaxLeast_max (fun j'' => popScore θ v.1 j'') j'
    have hpop : popGain θ v.1 s + Δ ≤ popGain θ v.1 (popSplit θ v) :=
      depth_uniform_margin_of_maximizer hp θ κ tmin hκ htmin hnr hties D v.1 hDsum
        (popSplit θ v) hmax s hs
    have hkN := hkcard hv
    have hwob : ∀ (t : Fin p) (kk : Fin n) (y : Fin n → Bool) (rr : Bool),
        |nodeScore θ M σ e v t y - nodeScore θ M σ e v t (Function.update y kk rr)| ≤ c := by
      intro t kk y rr
      refine le_trans (nodeScore_wobble_le θ σ B e v t hrle (nodeSet_shape_lt hDM hv t)
        hB.le hobs y kk rr) ?_
      rw [hcdef]
      split
      · gcongr
      · positivity
    have h1 : prodExp (rademacherLaw n) (nodeScore θ M σ e v s)
        = popGain θ v.1 s + σ ^ 2 / ((cellIdx e v).card : ℝ) :=
      prodExp_nodeScore θ σ e v s hrle (nodeSet_shape_lt hDM hv s)
    have h2 : prodExp (rademacherLaw n) (nodeScore θ M σ e v (popSplit θ v))
        = popGain θ v.1 (popSplit θ v) + σ ^ 2 / ((cellIdx e v).card : ℝ) :=
      prodExp_nodeScore θ σ e v (popSplit θ v) hrle (nodeSet_shape_lt hDM hv _)
    have huncond : respExp (fun _ : Unit => rademacherLaw n) b (nodeScore θ M σ e v s) + Δ
        ≤ respExp (fun _ : Unit => rademacherLaw n) b
            (nodeScore θ M σ e v (popSplit θ v)) := by
      show prodExp (rademacherLaw n) (nodeScore θ M σ e v s) + Δ
        ≤ prodExp (rademacherLaw n) (nodeScore θ M σ e v (popSplit θ v))
      rw [h1, h2]; linarith
    have hres := pinnedMargin_of_unconditional_margin
      (fun _ : Unit => rademacherLaw n) b hij (fun kk => rademacherLaw_total kk)
      (fun kk rr => rademacherLaw_nonneg kk rr)
      (nodeScore θ M σ e v s) (nodeScore θ M σ e v (popSplit θ v)) c Δ
      (hwob s) (hwob (popSplit θ v)) huncond yi yj
    have hc4 : 4 * c = 48 * B ^ 2 / k := by rw [hcdef]; ring
    linarith [hres]
  · intro b i j y y' _ hchosen _ _
    refine ⟨fun _ => False, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact treeLeaf_congr _ _ D hDM (fun v hv => hchosen v hv) x
    · intro x z hx _; exact hx
    · intro x z hx _; exact hx
    · simp [cellMass]
  · intro b i j y y' _ hchosen _ _
    refine ⟨fun _ => False, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact treeLeaf_congr _ _ D hDM (fun v hv => hchosen v hv) x
    · intro x z hx _; exact hx
    · intro x z hx _; exact hx
    · simp [cellMass]
  · norm_num

end Assembly

end BRTC.CART.RML
