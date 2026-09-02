import BRTC.CART.RecursiveCARTConsistency

/-!
# The pointwise `L²` risk of the **learned** recursive midpoint CART tree

The module `BRTC.CART.RecursiveCARTConsistency` proves a bias–variance risk
bound for the local average on a *fixed* cell, and separately proves that the
SBV H2.1 quantity of the learned tree tends to `0`.  Neither statement mentions
the cell `cartLeaf θ M σ D e () y x` actually produced by the response-dependent
tree, so neither is a consistency statement for the learned predictor.

This module closes that gap.  It

1. defines the **actual learned predictor**
   `cartPredict θ M σ D e x y = leafAvg θ M σ e (cartLeaf θ M σ D e () y x) y`;
2. defines the deterministic **population leaf**
   `popLeaf θ M D x = route (popSplit θ) D (rootCell p M) x` and *derives*, by
   exhibiting an explicit `GreedyRun p θ` whose split-count vector is the shape
   of the population route to `x`, that every coordinate of `popLeaf θ M D x`
   has been split at least `⌊(D − C_θ)/p⌋` times, `C_θ = p(K+1)` with `K` from
   `exists_ratio_exponent`; and that
   `card (cellIdx e (popLeaf θ M D x)) = 2^(pM − D)` whenever `D ≤ M`;
3. defines the **global good event** `globalGood` — every inspected score at
   every node of `nodeSet p M D` and every candidate coordinate is within
   `Δ_D/2` of its response expectation — and *proves*
   `globalGood y → cartLeaf θ M σ D e () y x = popLeaf θ M D x`, from the
   derived margin, `chosen_split_eq_of_small_deviation` and `treeLeaf_congr`;
4. bounds the bad event by the explicit finite product bound
   `P(globalGoodᶜ) ≤ 2 J_D exp(−k_D Δ_D²/(1152 B⁴))`, reusing
   `finiteGridCART_marginFailure_prob_le`;
5. proves `|cartPredict| ≤ B`, `|regFun| ≤ B`, splits the *actual* learned-tree
   risk along `globalGood`, and deduces
   `learnedCartRisk ≤ riskBound p c M θ σ C_θ + 4B² P(globalGoodᶜ)`;
6. concludes `recursive_midpoint_cart_pointwise_L2_consistency`: the literal
   risk of the learned predictor tends to `0`, and the conjunction with the
   exact SBV H2.1 quantity tending to `0`.
-/

namespace BRTC.CART.RML

open Finset Filter
open BRTC.CART BRTC.CART.SBVExact BRTC.CART.FiniteGrid BRTC.CART.FiniteMcDiarmid
open scoped Topology

/-! ## 1.  The learned predictor and the population leaf -/

section Predictor

variable {p M n : ℕ}

/-- **The actual learned predictor**: the local average of the observed
responses in the leaf of the *learned* (response-dependent) tree that contains
the query `x`. -/
noncomputable def cartPredict [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (x : BitIdx p M → Bool) (y : Fin n → Bool) : ℝ :=
  leafAvg θ M σ e (cartLeaf θ M σ D e () y x) y

/-- The deterministic population leaf: the cell reached by routing `x` through
the *population* split rule for `D` levels. -/
noncomputable def popLeaf [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (D : ℕ)
    (x : BitIdx p M → Bool) : Cell p M :=
  route (popSplit θ) D (rootCell p M) x

/-- One step of the routing recursion. -/
def stepCell (ch : Cell p M → Fin p) (x : BitIdx p M → Bool) (v : Cell p M) : Cell p M :=
  childOf v (ch v) (sideBit v (ch v) x)

/-- Routing is the forward iteration of `stepCell`. -/
lemma route_eq_iterate (ch : Cell p M → Fin p) (x : BitIdx p M → Bool) :
    ∀ (d : ℕ) (v : Cell p M), route ch d v x = (stepCell ch x)^[d] v := by
  intro d
  induction d with
  | zero => intro v; rfl
  | succ d ih =>
      intro v
      show route ch d (stepCell ch x v) x = _
      rw [ih, Function.iterate_succ_apply]

/-- The population route to `x`, as a forward path. -/
noncomputable def popPath [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (x : BitIdx p M → Bool)
    (t : ℕ) : Cell p M :=
  (stepCell (popSplit θ) x)^[t] (rootCell p M)

lemma popPath_succ [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (x : BitIdx p M → Bool) (t : ℕ) :
    popPath θ M x (t + 1) = stepCell (popSplit θ) x (popPath θ M x t) := by
  unfold popPath
  rw [Function.iterate_succ_apply']

lemma popLeaf_eq_popPath [NeZero p] (θ : Fin p → ℝ) (M D : ℕ) (x : BitIdx p M → Bool) :
    popLeaf θ M D x = popPath θ M x D :=
  route_eq_iterate _ _ D _

/-- **The population route is a greedy run.**  The split-count vector of the
population route to `x` is exactly the state of the greedy population process
of `BRTC.CART.GreedyMidpointBalancing`; this is what lets `GreedyRun.depth_ge`
be *applied* rather than assumed. -/
noncomputable def popGreedyRun [NeZero p] (θ : Fin p → ℝ) (M : ℕ)
    (x : BitIdx p M → Bool) : GreedyRun p θ where
  r := fun t => (popPath θ M x t).1
  sel := fun t => popSplit θ (popPath θ M x t)
  init := fun _ => rfl
  argmax := fun t j => argmaxLeast_max (fun i => popScore θ (popPath θ M x t).1 i) j
  step := fun t => by rw [popPath_succ]; rfl

end Predictor

/-! ## 2.  Geometry of the population leaf -/

section PopGeometry

variable {p M n : ℕ}

/-- Exactly `D` splits have been performed at the depth-`D` population leaf. -/
lemma popLeaf_sum_shape [NeZero p] (θ : Fin p → ℝ) (M D : ℕ) (x : BitIdx p M → Bool) :
    ∑ i, (popLeaf θ M D x).1 i = D := by
  rw [popLeaf_eq_popPath]
  exact (popGreedyRun θ M x).sum_r D

lemma popLeaf_shape_le [NeZero p] (θ : Fin p → ℝ) (M D : ℕ) (hDM : D ≤ M)
    (x : BitIdx p M → Bool) (i : Fin p) : (popLeaf θ M D x).1 i ≤ M := by
  have h := popLeaf_sum_shape θ M D x
  have hle : (popLeaf θ M D x).1 i ≤ ∑ j, (popLeaf θ M D x).1 j := coord_le_sum _ i
  omega

/-- **Derived balancing of the population leaf.**  Every coordinate of the
depth-`D` population leaf has been split at least `⌊(D − C_θ)/p⌋` times, with
`C_θ = p(K+1)` and `K` from `exists_ratio_exponent`. -/
theorem popLeaf_depth_ge [NeZero p] (hp : 0 < p) (θ : Fin p → ℝ) (hθ : ∀ j, θ j ≠ 0)
    (K : ℕ) (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2) (M D : ℕ)
    (x : BitIdx p M → Bool) (i : Fin p) :
    (D - p * (K + 1)) / p ≤ (popLeaf θ M D x).1 i := by
  rw [popLeaf_eq_popPath]
  exact (popGreedyRun θ M x).depth_ge hp hθ K hK D i

/-- **Exact leaf size.**  The depth-`D` population leaf contains exactly
`2^(pM − D)` design points. -/
theorem card_cellIdx_popLeaf [NeZero p] (θ : Fin p → ℝ) (M D : ℕ) (hDM : D ≤ M)
    (e : Fin n ≃ (BitIdx p M → Bool)) (x : BitIdx p M → Bool) :
    (cellIdx e (popLeaf θ M D x)).card = 2 ^ (p * M - D) := by
  rw [card_cellIdx, freeCount_eq _ (popLeaf_shape_le θ M D hDM x), popLeaf_sum_shape]

/-- The query lies in the cell it is routed to. -/
lemma inCell_route (ch : Cell p M → Fin p) (x : BitIdx p M → Bool) :
    ∀ (d : ℕ) (v : Cell p M), (∑ i, v.1 i) + d ≤ M → inCell v.1 v.2 x →
      inCell (route ch d v x).1 (route ch d v x).2 x := by
  intro d
  induction d with
  | zero => intro v _ hv; exact hv
  | succ d ih =>
      intro v hsum hv
      have hjM : v.1 (ch v) < M := by
        have := coord_le_sum v.1 (ch v); omega
      show inCell (route ch d (childOf v (ch v) (sideBit v (ch v) x)) x).1
        (route ch d (childOf v (ch v) (sideBit v (ch v) x)) x).2 x
      refine ih _ ?_ ?_
      · have hs : ∑ i, (childOf v (ch v) (sideBit v (ch v) x)).1 i = (∑ i, v.1 i) + 1 :=
          sum_childShape v.1 (ch v)
        omega
      · exact (mem_childOf v (ch v) hjM _ x).mpr ⟨hv, rfl⟩

lemma inCell_popLeaf [NeZero p] (θ : Fin p → ℝ) (M D : ℕ) (hDM : D ≤ M)
    (x : BitIdx p M → Bool) : inCell (popLeaf θ M D x).1 (popLeaf θ M D x).2 x := by
  refine inCell_route (popSplit θ) x D (rootCell p M) ?_ (fun q hq => by simp [rootCell] at hq)
  rw [sum_rootCell]; omega

end PopGeometry

/-! ## 3.  The global good event -/

section GoodEvent

variable {p M n : ℕ}

/-- **The global good event.**  Every inspected empirical score — at every node
of `nodeSet p M D` and every candidate coordinate — is within `Δ_D/2` of its
response expectation.  This is exactly the deviation threshold that preserves
the derived population margin `Δ_D`. -/
def globalGood [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (κ tmin : ℝ) (y : Fin n → Bool) : Prop :=
  ∀ v ∈ nodeSet p M D, ∀ j : Fin p,
    |nodeScore θ M σ e v j y - prodExp (rademacherLaw n) (nodeScore θ M σ e v j)|
      < deltaD p κ tmin D / 2

noncomputable instance globalGood_decidable [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (κ tmin : ℝ) :
    DecidablePred (globalGood θ M σ D e κ tmin) := by
  unfold globalGood; infer_instance

/-- On the good event the learned split at every reachable node is the
population split. -/
theorem chosenSplit_eq_popSplit_of_globalGood [NeZero p] (hp : 0 < p)
    (θ : Fin p → ℝ) (σ κ tmin : ℝ) (D : ℕ) (e : Fin n ≃ (BitIdx p M → Bool))
    (hDM : D ≤ M) (hκ : 0 ≤ κ) (htmin : ∀ j, tmin ≤ θ j ^ 2)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (y : Fin n → Bool) (hy : globalGood θ M σ D e κ tmin y) :
    ∀ v ∈ nodeSet p M D, chosenSplit θ M σ e y v = popSplit θ v := by
  intro v hv
  have hrle : ∀ i, v.1 i ≤ M := nodeSet_shape_le hDM hv
  have hDsum : ∑ i, v.1 i ≤ D := le_of_lt ((mem_nodeSet v).mp hv).1
  have hpm : ∀ j : Fin p, prodExp (rademacherLaw n) (nodeScore θ M σ e v j)
      = popGain θ v.1 j + σ ^ 2 / ((cellIdx e v).card : ℝ) := fun j =>
    prodExp_nodeScore θ σ e v j hrle (nodeSet_shape_lt hDM hv j)
  have hmaxpop : ∀ j', popScore θ v.1 j' ≤ popScore θ v.1 (popSplit θ v) :=
    fun j' => argmaxLeast_max (fun j'' => popScore θ v.1 j'') j'
  refine chosen_split_eq_of_small_deviation (univ : Finset (Fin p))
    (fun j => nodeScore θ M σ e v j y)
    (fun j => prodExp (rademacherLaw n) (nodeScore θ M σ e v j))
    (deltaD p κ tmin D) (popSplit θ v) (chosenSplit θ M σ e y v)
    (Finset.mem_univ _) (Finset.mem_univ _)
    (fun s _ => argmaxLeast_max (fun j => nodeScore θ M σ e v j y) s)
    (fun s _ hs => ?_) (fun s _ => hy v hv s)
  have hpop : popGain θ v.1 s + deltaD p κ tmin D ≤ popGain θ v.1 (popSplit θ v) :=
    depth_uniform_margin_of_maximizer hp θ κ tmin hκ htmin hnr hties D v.1 hDsum
      (popSplit θ v) hmaxpop s hs
  simp only [hpm]
  linarith

/-- **The learned tree equals the population tree on the good event.**  Derived
from the population margin, score concentration and `treeLeaf_congr`. -/
theorem cartLeaf_eq_popLeaf_of_globalGood [NeZero p] (hp : 0 < p)
    (θ : Fin p → ℝ) (σ κ tmin : ℝ) (D : ℕ) (e : Fin n ≃ (BitIdx p M → Bool))
    (hDM : D ≤ M) (hκ : 0 ≤ κ) (htmin : ∀ j, tmin ≤ θ j ^ 2)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (y : Fin n → Bool) (hy : globalGood θ M σ D e κ tmin y) (x : BitIdx p M → Bool) :
    cartLeaf θ M σ D e () y x = popLeaf θ M D x :=
  treeLeaf_congr _ _ D hDM
    (chosenSplit_eq_popSplit_of_globalGood hp θ σ κ tmin D e hDM hκ htmin hnr hties y hy) x

end GoodEvent

/-! ## 4.  The bad event -/

section BadEvent

variable {p M n : ℕ}

/-- The probability of the complement of the global good event. -/
noncomputable def badProb [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (κ tmin : ℝ) : ℝ :=
  ∑ y ∈ univ.filter (fun y => ¬ globalGood θ M σ D e κ tmin y),
    prodWeight (rademacherLaw n) y

lemma badProb_nonneg [NeZero p] (θ : Fin p → ℝ) (M : ℕ) (σ : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (κ tmin : ℝ) :
    0 ≤ badProb θ M σ D e κ tmin :=
  Finset.sum_nonneg fun y _ => prodWeight_nonneg (fun i b => rademacherLaw_nonneg i b) y

/-- **Explicit bad-event bound.**  With the verified constant `1152`,

  `P(globalGoodᶜ) ≤ 2 J_D exp(−k_D Δ_D² / (1152 B⁴))`,   `J_D = p Dᵖ 2^D`. -/
theorem badProb_le [NeZero p] (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (hDM : D ≤ M) (hB : 0 < B)
    (hobs : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (hdelta : 0 ≤ deltaD p κ tmin D) :
    badProb θ M σ D e κ tmin
      ≤ 2 * ((JD p D : ℕ) : ℝ)
          * Real.exp (-(kD p M D * (deltaD p κ tmin D) ^ 2) / (1152 * B ^ 4)) := by
  classical
  set k : ℝ := kD p M D with hkdef
  have hk : 0 < k := by rw [hkdef, kD]; positivity
  have hkcard : ∀ {v : Cell p M}, v ∈ nodeSet p M D → k ≤ ((cellIdx e v).card : ℝ) := by
    intro v hv
    have h := nodeSet_card_ge hDM e hv
    have h2 : ((2 ^ (p * M - D) : ℕ) : ℝ) ≤ ((cellIdx e v).card : ℝ) := by exact_mod_cast h
    rw [hkdef, kD]
    push_cast at h2
    exact h2
  have hset : univ.filter (fun y : Fin n → Bool => ¬ globalGood θ M σ D e κ tmin y)
      = univ.filter (fun y => ∃ vs ∈ (nodeSet p M D) ×ˢ (univ : Finset (Fin p)),
          deltaD p κ tmin D / 2
            ≤ |(fun (vs : Cell p M × Fin p) (y : Fin n → Bool) =>
                  nodeScore θ M σ e vs.1 vs.2 y) vs y
                - pexp (rademacherLaw n) (fun y => nodeScore θ M σ e vs.1 vs.2 y)|) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, globalGood, not_forall, not_lt,
      Finset.mem_product]
    constructor
    · rintro ⟨v, hv, j, hj⟩
      exact ⟨(v, j), by simp [hv], hj⟩
    · rintro ⟨vs, hvs, hle⟩
      exact ⟨vs.1, by simpa using hvs, vs.2, hle⟩
  have hmain := finiteGridCART_marginFailure_prob_le (idx := Cell p M × Fin p)
    (rademacherLaw n) (fun i b => rademacherLaw_nonneg i b) (fun i => rademacherLaw_total i)
    ((nodeSet p M D) ×ˢ (univ : Finset (Fin p))) ((JD p D : ℕ) : ℝ) ?_
    (fun vs y => nodeScore θ M σ e vs.1 vs.2 y)
    (fun vs i => if i ∈ cellIdx e vs.1 then 12 * B ^ 2 / ((cellIdx e vs.1).card : ℝ) else 0)
    ?_ ?_ B k (deltaD p κ tmin D) hB hk hdelta ?_
  · rw [badProb, hset]
    exact hmain
  · have hcard : ((nodeSet p M D) ×ˢ (univ : Finset (Fin p))).card
        = (nodeSet p M D).card * p := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have h2 : (nodeSet p M D).card * p ≤ JD p D := by
      rw [JD]
      calc (nodeSet p M D).card * p ≤ (D ^ p * 2 ^ D) * p :=
            Nat.mul_le_mul_right _ (card_nodeSet_le D)
        _ = p * (D ^ p * 2 ^ D) := by ring
    exact_mod_cast h2
  · intro vs i
    dsimp only
    split
    · positivity
    · exact le_rfl
  · intro vs hvs i y r
    rw [Finset.mem_product] at hvs
    exact nodeScore_wobble_le θ σ B e vs.1 vs.2 (nodeSet_shape_le hDM hvs.1)
      (nodeSet_shape_lt hDM hvs.1 vs.2) hB.le hobs y i r
  · intro vs hvs
    rw [Finset.mem_product] at hvs
    dsimp only
    rw [sum_ite_sq]
    have hkN := hkcard hvs.1
    have hN0 : (0:ℝ) < ((cellIdx e vs.1).card : ℝ) := lt_of_lt_of_le hk hkN
    have hrw : ((cellIdx e vs.1).card : ℝ) * (12 * B ^ 2 / ((cellIdx e vs.1).card : ℝ)) ^ 2
        = 144 * B ^ 4 / ((cellIdx e vs.1).card : ℝ) := by field_simp; ring
    rw [hrw]
    gcongr

end BadEvent

/-! ## 5.  Boundedness of the learned predictor and the good/bad decomposition -/

section Decomposition

variable {p M n : ℕ}

/-- **The learned prediction is bounded by `B`.** -/
theorem abs_cartPredict_le [NeZero p] (θ : Fin p → ℝ) (σ B : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (hB : 0 ≤ B)
    (hobs : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (x : BitIdx p M → Bool) (y : Fin n → Bool) :
    |cartPredict θ M σ D e x y| ≤ B :=
  abs_mean_le (obsVal θ M σ e y) B hB (hobs y)

/-- **The regression function is bounded by `B`.**  This is a consequence of the
bounded-response hypothesis: the two noise signs at a design point give
`|m ± σ| ≤ B`. -/
theorem abs_regFun_le (θ : Fin p → ℝ) (σ B : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (hobs : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (x : BitIdx p M → Bool) : |regFun θ M x| ≤ B := by
  classical
  set i : Fin n := e.symm x with hi
  have hex : e i = x := by rw [hi]; exact e.apply_symm_apply x
  have h1 := hobs (fun _ => true) i
  have h2 := hobs (fun _ => false) i
  rw [obsVal, hex] at h1 h2
  simp only [noiseVal, if_pos] at h1 h2
  have h1' : |regFun θ M x + σ| ≤ B := by simpa using h1
  have h2' : |regFun θ M x + -σ| ≤ B := by simpa using h2
  rw [abs_le] at h1' h2' ⊢
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- The pointwise squared error of the learned predictor never exceeds `4B²`. -/
theorem sq_error_le [NeZero p] (θ : Fin p → ℝ) (σ B : ℝ) (D : ℕ)
    (e : Fin n ≃ (BitIdx p M → Bool)) (hB : 0 ≤ B)
    (hobs : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (x : BitIdx p M → Bool) (y : Fin n → Bool) :
    (cartPredict θ M σ D e x y - regFun θ M x) ^ 2 ≤ 4 * B ^ 2 := by
  have h1 := abs_cartPredict_le θ σ B D e hB hobs x y
  have h2 := abs_regFun_le θ σ B e hobs x
  rw [abs_le] at h1 h2
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **The good-event / bad-event risk decomposition, for the actual learned
tree.**  On the good event the learned leaf *is* the population leaf, whose
risk is controlled by the already proved fixed-cell bias–variance bound; off it
the deterministic bound `4B²` applies. -/
theorem learnedCartRisk_le [NeZero p] {c : ℝ} (hp : 0 < p)
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (e : Fin n ≃ (BitIdx p M → Bool))
    (hDM : depthOf p c M ≤ M) (hB : 0 < B)
    (hobs : ∀ (y : Fin n → Bool) (i : Fin n), |obsVal θ M σ e y i| ≤ B)
    (hκ : 0 ≤ κ) (htmin : ∀ j, tmin ≤ θ j ^ 2)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (hθ : ∀ j, θ j ≠ 0) (K : ℕ) (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2)
    (x : BitIdx p M → Bool) :
    prodExp (rademacherLaw n)
        (fun y => (cartPredict θ M σ (depthOf p c M) e x y - regFun θ M x) ^ 2)
      ≤ riskBound p c M θ σ (p * (K + 1))
        + 4 * B ^ 2 * badProb θ M σ (depthOf p c M) e κ tmin := by
  classical
  set D := depthOf p c M with hD
  set G : (Fin n → Bool) → Prop := fun y => globalGood θ M σ D e κ tmin y with hG
  set W : (Fin n → Bool) → ℝ := fun y => prodWeight (rademacherLaw n) y with hW
  set f : (Fin n → Bool) → ℝ := fun y => (cartPredict θ M σ D e x y - regFun θ M x) ^ 2 with hf
  set v : Cell p M := popLeaf θ M D x with hv
  set g : (Fin n → Bool) → ℝ := fun y => (leafAvg θ M σ e v y - regFun θ M x) ^ 2 with hg
  have hWnn : ∀ y, 0 ≤ W y := fun y =>
    prodWeight_nonneg (fun i b => rademacherLaw_nonneg i b) y
  have hcard : (cellIdx e v).card = 2 ^ (p * M - D) := card_cellIdx_popLeaf θ M D hDM e x
  have hkpos : 0 < (cellIdx e v).card := by rw [hcard]; exact Nat.two_pow_pos _
  -- the fixed-cell bias–variance bound for the population leaf
  have hfixed : prodExp (rademacherLaw n) g ≤ riskBound p c M θ σ (p * (K + 1)) := by
    refine le_trans (leaf_risk_le θ σ e v hkpos x (inCell_popLeaf θ M D hDM x)
      ((D - p * (K + 1)) / p) (fun i => popLeaf_depth_ge hp θ hθ K hK M D x i)) ?_
    rw [riskBound, hcard]
    have : ((2 ^ (p * M - D) : ℕ) : ℝ) = kD p M D := by rw [kD]; push_cast; ring
    rw [this]
  -- split the actual learned risk
  have hsplit : prodExp (rademacherLaw n) f
      = ∑ y ∈ univ.filter G, W y * f y + ∑ y ∈ univ.filter (fun y => ¬ G y), W y * f y := by
    rw [Finset.sum_filter_add_sum_filter_not]
    rfl
  have hgood : ∑ y ∈ univ.filter G, W y * f y ≤ riskBound p c M θ σ (p * (K + 1)) := by
    have hcongr : ∀ y ∈ univ.filter G, W y * f y = W y * g y := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have heq : cartLeaf θ M σ D e () y x = v :=
        cartLeaf_eq_popLeaf_of_globalGood hp θ σ κ tmin D e hDM hκ htmin hnr hties y hy.2 x
      have hpred : cartPredict θ M σ D e x y = leafAvg θ M σ e v y := by
        unfold cartPredict; rw [heq]
      rw [hf, hg]
      simp only [hpred]
    rw [Finset.sum_congr rfl hcongr]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y _ _ => mul_nonneg (hWnn y) (by positivity))) ?_
    exact hfixed
  have hbad : ∑ y ∈ univ.filter (fun y => ¬ G y), W y * f y
      ≤ 4 * B ^ 2 * badProb θ M σ D e κ tmin := by
    rw [badProb, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hfy : f y ≤ 4 * B ^ 2 := sq_error_le θ σ B D e hB.le hobs x y
    calc W y * f y ≤ W y * (4 * B ^ 2) := mul_le_mul_of_nonneg_left hfy (hWnn y)
      _ = 4 * B ^ 2 * W y := by ring
  rw [hsplit]
  linarith

end Decomposition

/-! ## 6.  The learned tree is pointwise `L²` consistent -/

section Asymptotic

variable {p : ℕ} {c : ℝ}

/-- The explicit bad-event bound along the depth schedule. -/
noncomputable def badBound (p : ℕ) (c : ℝ) (M : ℕ) (κ tmin B : ℝ) : ℝ :=
  2 * ((JD p (depthOf p c M) : ℕ) : ℝ)
    * Real.exp (-(kD p M (depthOf p c M) * (deltaD p κ tmin (depthOf p c M)) ^ 2)
        / (1152 * B ^ 4))

/-- The square root of the Target-4 bound: `2 J_D exp(−k_D γ_D²/(1152B⁴)) → 0`. -/
lemma tendsto_marginFailureBound_zero (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p)
    (κ tmin B : ℝ) (hA : 0 < κ * tmin / 16) (hB : 0 < B) :
    Tendsto (fun M : ℕ => 2 * ((JD p (depthOf p c M) : ℕ) : ℝ)
        * Real.exp (-(kD p M (depthOf p c M) * (gammaD p M (depthOf p c M) κ tmin B) ^ 2)
            / (1152 * B ^ 4))) atTop (𝓝 0) := by
  have h := tendsto_hsbvBound_zero hp hc hcp κ tmin B hA hB
  have h2 : Tendsto (fun M : ℕ => Real.sqrt (hsbvBound p c M κ tmin B / 4)) atTop (𝓝 0) := by
    have hc4 : Tendsto (fun M : ℕ => hsbvBound p c M κ tmin B / 4) atTop (𝓝 0) := by
      simpa using h.div_const 4
    have hcomp := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hc4
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  refine h2.congr fun M => ?_
  set u : ℝ := 2 * ((JD p (depthOf p c M) : ℕ) : ℝ)
    * Real.exp (-(kD p M (depthOf p c M) * (gammaD p M (depthOf p c M) κ tmin B) ^ 2)
        / (1152 * B ^ 4)) with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hval : hsbvBound p c M κ tmin B / 4 = u ^ 2 := by rw [hsbvBound, hu]; ring
  rw [hval, Real.sqrt_sq hu0]

/-- **The bad event is asymptotically negligible.** -/
theorem tendsto_badBound_zero (hp : 0 < p) (hc : 0 ≤ c) (hcp : c * (p + 4) < p)
    (κ tmin B : ℝ) (hA : 0 < κ * tmin / 16) (hB : 0 < B) :
    Tendsto (fun M : ℕ => badBound p c M κ tmin B) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun M => by unfold badBound; positivity) ?_
    (tendsto_marginFailureBound_zero hp hc hcp κ tmin B hA hB)
  filter_upwards [eventually_gammaD_pos hp hc hcp κ tmin B hA hB] with M hM
  set D := depthOf p c M with hD
  have hk : (0:ℝ) < kD p M D := by unfold kD; positivity
  have hgam : gammaD p M D κ tmin B ≤ deltaD p κ tmin D := by
    have hpos : (0:ℝ) < 48 * B ^ 2 / kD p M D := by positivity
    unfold gammaD
    linarith
  have hgam0 : 0 < gammaD p M D κ tmin B := hM.2
  have hsq : (gammaD p M D κ tmin B) ^ 2 ≤ (deltaD p κ tmin D) ^ 2 := by nlinarith
  unfold badBound
  have hexp : Real.exp (-(kD p M D * (deltaD p κ tmin D) ^ 2) / (1152 * B ^ 4))
      ≤ Real.exp (-(kD p M D * (gammaD p M D κ tmin B) ^ 2) / (1152 * B ^ 4)) := by
    refine Real.exp_le_exp.2 ?_
    have hden : (0:ℝ) < 1152 * B ^ 4 := by positivity
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith [hk]
  have hJ : (0:ℝ) ≤ 2 * ((JD p D : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left hexp hJ

/-- Nonnegativity of a `prodExp` of squares. -/
lemma prodExp_sq_nonneg {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    0 ≤ prodExp (rademacherLaw n) (fun y => (F y) ^ 2) := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (sq_nonneg _)
  exact Finset.prod_nonneg fun i _ => rademacherLaw_nonneg i (y i)

/-- **The pointwise `L²` risk of the learned tree, with all inputs derived.**

For every resolution `M` the risk of the *actual learned predictor* at the query
`x M` is bounded by the fixed-cell risk bound of the population leaf plus
`4B²` times the explicit bad-event probability. -/
theorem learnedCartRisk_le_of_schedule [NeZero p] (hp : 0 < p) (hcp1 : c * p ≤ 1)
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (hB : 0 < B) (hκ : 0 ≤ κ)
    (htmin : ∀ j, tmin ≤ θ j ^ 2) (hA : 0 < κ * tmin / 16)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (hθ : ∀ j, θ j ≠ 0) (K : ℕ) (hK : ∀ i j : Fin p, θ j ^ 2 ≤ 4 ^ K * θ i ^ 2)
    (n : ℕ → ℕ) (e : ∀ M, Fin (n M) ≃ (BitIdx p M → Bool))
    (hobs : ∀ M (y : Fin (n M) → Bool) (i : Fin (n M)), |obsVal θ M σ (e M) y i| ≤ B)
    (x : ∀ M, BitIdx p M → Bool) (M : ℕ) :
    prodExp (rademacherLaw (n M))
        (fun y => (cartPredict θ M σ (depthOf p c M) (e M) (x M) y - regFun θ M (x M)) ^ 2)
      ≤ riskBound p c M θ σ (p * (K + 1)) + 4 * B ^ 2 * badBound p c M κ tmin B := by
  have hDM : depthOf p c M ≤ M := depthOf_le_M hcp1 M
  have hdelta : 0 ≤ deltaD p κ tmin (depthOf p c M) := by
    unfold deltaD; positivity
  have h1 := learnedCartRisk_le (c := c) hp θ σ B κ tmin (e M) hDM hB (hobs M) hκ htmin
    hnr hties hθ K hK (x M)
  have h2 := badProb_le θ σ B κ tmin (depthOf p c M) (e M) hDM hB (hobs M) hdelta
  have hB2 : (0:ℝ) ≤ 4 * B ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h2 hB2
  rw [badBound]
  linarith

/-- **THE LEARNED-TREE POINTWISE `L²` CONSISTENCY THEOREM.**

For the recursively grown, genuinely response-dependent depth-`D_n` midpoint
CART on the exactly balanced dyadic design, and for an arbitrary query sequence
`x`, the `L²` risk of the **actual learned predictor**

  `cartPredict θ M σ D_n (e M) (x M) y
     = leafAvg θ M σ (e M) (cartLeaf θ M σ D_n (e M) () y (x M)) y`

tends to `0`.  Every ingredient — the population margin, the greedy balancing
and hence the cell shrinkage, the leaf size, the score concentration and the
identification of the learned leaf with the population leaf on the good event —
is derived from the primitive linear model and the stated hypotheses. -/
theorem recursive_midpoint_cart_pointwise_L2_consistency [NeZero p]
    (hp : 0 < p) (hc : 0 < c) (hcp : c * (p + 4) < p) (hcp1 : c * p ≤ 1)
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (hB : 0 < B) (hκ : 0 ≤ κ)
    (htmin : ∀ j, tmin ≤ θ j ^ 2) (hA : 0 < κ * tmin / 16)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (n : ℕ → ℕ) (e : ∀ M, Fin (n M) ≃ (BitIdx p M → Bool))
    (hobs : ∀ M (y : Fin (n M) → Bool) (i : Fin (n M)), |obsVal θ M σ (e M) y i| ≤ B)
    (x : ∀ M, BitIdx p M → Bool) :
    Tendsto
      (fun M : ℕ =>
        prodExp (rademacherLaw (n M))
          (fun y =>
            (cartPredict θ M σ (depthOf p c M) (e M) (x M) y - regFun θ M (x M)) ^ 2))
      atTop (𝓝 0) := by
  have htpos : 0 < tmin := by
    by_contra hcon
    push_neg at hcon
    have : κ * tmin ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ hcon
    linarith [hA]
  have hθ : ∀ j, θ j ≠ 0 := by
    intro j hj
    have := htmin j
    rw [hj] at this
    simp at this
    linarith
  obtain ⟨K, hK⟩ := exists_ratio_exponent hp θ hθ
  have hlim : Tendsto
      (fun M : ℕ => riskBound p c M θ σ (p * (K + 1)) + 4 * B ^ 2 * badBound p c M κ tmin B)
      atTop (𝓝 0) := by
    have h1 := tendsto_riskBound_zero hp hc hcp θ σ (p * (K + 1))
    have h2 := (tendsto_badBound_zero hp hc.le hcp κ tmin B hA hB).const_mul (4 * B ^ 2)
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun M => prodExp_sq_nonneg _)
    (Eventually.of_forall fun M => ?_) hlim
  exact learnedCartRisk_le_of_schedule hp hcp1 θ σ B κ tmin hB hκ htmin hA hnr hties
    hθ K hK n e hobs x M

/-- **The two headline limits together.**  The `L²` risk of the actual learned
tree tends to `0`, and so does the exact SBV H2.1 quantity of the same learned
tree. -/
theorem recursive_midpoint_cart_risk_and_hsbv_tendsto_zero [NeZero p]
    (hp : 0 < p) (hc : 0 < c) (hcp : c * (p + 4) < p) (hcp1 : c * p ≤ 1)
    (θ : Fin p → ℝ) (σ B κ tmin : ℝ) (hB : 0 < B) (hκ : 0 ≤ κ)
    (htmin : ∀ j, tmin ≤ θ j ^ 2) (hA : 0 < κ * tmin / 16)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (n : ℕ → ℕ) (e : ∀ M, Fin (n M) ≃ (BitIdx p M → Bool))
    (hobs : ∀ M (y : Fin (n M) → Bool) (i : Fin (n M)), |obsVal θ M σ (e M) y i| ≤ B)
    (x : ∀ M, BitIdx p M → Bool) :
    Tendsto
      (fun M : ℕ =>
        prodExp (rademacherLaw (n M))
          (fun y =>
            (cartPredict θ M σ (depthOf p c M) (e M) (x M) y - regFun θ M (x M)) ^ 2))
      atTop (𝓝 0)
    ∧ Tendsto (fun M : ℕ =>
        exactSbvH2 (fun _ : Unit => (1:ℝ)) (fun _ : Unit => rademacherLaw (n (M + 1)))
          (connCoord (uniformX p (M + 1) (n (M + 1)))
            (cartLeaf θ (M + 1) σ (depthOf p c (M + 1)) (e (M + 1)))
            (fun _ i => (e (M + 1)) i))
          (connCoord (uniformX p (M + 1) (n (M + 1)))
            (cartLeaf θ (M + 1) σ (depthOf p c (M + 1)) (e (M + 1)))
            (fun _ i => (e (M + 1)) i)) (pairSet_nonempty_of_design hp n e M))
      atTop (𝓝 0) :=
  ⟨recursive_midpoint_cart_pointwise_L2_consistency hp hc hcp hcp1 θ σ B κ tmin hB hκ htmin
      hA hnr hties n e hobs x,
    recursive_cart_hsbv_tendsto_zero hp hc hcp hcp1 θ σ B κ tmin hB hκ htmin hA hnr hties
      n e hobs⟩

end Asymptotic

end BRTC.CART.RML

section AxiomAudit

#print axioms BRTC.CART.RML.popLeaf_depth_ge
#print axioms BRTC.CART.RML.card_cellIdx_popLeaf
#print axioms BRTC.CART.RML.cartLeaf_eq_popLeaf_of_globalGood
#print axioms BRTC.CART.RML.badProb_le
#print axioms BRTC.CART.RML.abs_cartPredict_le
#print axioms BRTC.CART.RML.abs_regFun_le
#print axioms BRTC.CART.RML.learnedCartRisk_le
#print axioms BRTC.CART.RML.tendsto_badBound_zero
#print axioms BRTC.CART.RML.recursive_midpoint_cart_pointwise_L2_consistency
#print axioms BRTC.CART.RML.recursive_midpoint_cart_risk_and_hsbv_tendsto_zero

end AxiomAudit
