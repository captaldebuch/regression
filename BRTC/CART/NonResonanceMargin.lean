import BRTC.CART.GreedyMidpointBalancing

/-!
# Target 3: the derived winner–runner-up population margin

The primitive assumption on the coefficient vector is the *non-resonance*
condition

  `|θ_i² 4^(−r) − θ_j² 4^(−s)| ≥ κ max(θ_i² 4^(−r), θ_j² 4^(−s))`

for distinct coordinates `i ≠ j` and all `r, s : ℕ` **whenever the two
quantities are unequal** (`NonResonant`).  As stated this condition says
nothing at exact equality, so it is paired with the genericity condition
`NoTies`, which forbids exact equality.

We prove:

* `derived_margin` — at *every* dyadic cell the population CART gains have a
  unique maximizer, separated from all competitors by
  `Δ ≥ (κ/16) · max_j θ_j² 4^(−r_j)`;
* `depth_uniform_margin` — for every cell of total depth at most `D`,
  `Δ ≥ (κ θ_min²/16) · 4^(−⌊D/p⌋)`, an explicit depth-uniform bound;
* `sqrtTwo_nonResonant` / `sqrtTwo_noTies` — the pair `θ = (1, √2)` with
  `κ = 1/2` satisfies both conditions, so they are not vacuous;
* `tied_coefficients_break_noTies` and `tie_breaks_are_not_enough` — the exact
  equality case is a **real counterexample**, not a nuisance: with `θ = (1,1)`
  the two population gains coincide at the root, the derived margin is `0`, and
  for every `η > 0` there are two response configurations whose empirical
  scores are within `η` of the tied population scores but whose deterministic
  argmaxes differ.  No tie-breaking rule can restore response stability, so the
  genericity hypothesis `NoTies` is necessary and not merely convenient.
-/

namespace BRTC.CART.RML

open Finset

section Conditions

variable {p : ℕ}

/-- The primitive coefficient non-resonance condition, with the constant `κ`.
It constrains only *unequal* pairs, exactly as stated. -/
def NonResonant (p : ℕ) (θ : Fin p → ℝ) (κ : ℝ) : Prop :=
  ∀ i j : Fin p, i ≠ j → ∀ r s : ℕ,
    θ i ^ 2 * (1/4 : ℝ) ^ r ≠ θ j ^ 2 * (1/4 : ℝ) ^ s →
      κ * max (θ i ^ 2 * (1/4 : ℝ) ^ r) (θ j ^ 2 * (1/4 : ℝ) ^ s)
        ≤ |θ i ^ 2 * (1/4 : ℝ) ^ r - θ j ^ 2 * (1/4 : ℝ) ^ s|

/-- Genericity: no exact resonance ever occurs between distinct coordinates. -/
def NoTies (p : ℕ) (θ : Fin p → ℝ) : Prop :=
  ∀ i j : Fin p, i ≠ j → ∀ r s : ℕ,
    θ i ^ 2 * (1/4 : ℝ) ^ r ≠ θ j ^ 2 * (1/4 : ℝ) ^ s

end Conditions

section DerivedMargin

variable {p : ℕ}

/-- **TARGET 3 (cellwise).**  At every dyadic cell the population CART gain has
a maximizer `jstar`, and every other coordinate is behind by at least
`(κ/16) · max_j θ_j² 4^(−r_j)`.  Nothing is assumed about margins: the gap is
computed from `θ` and the non-resonance constant. -/
theorem margin_of_maximizer (θ : Fin p → ℝ) (κ : ℝ)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ) (r : Fin p → ℕ) (jstar : Fin p)
    (hmax : ∀ j, popScore θ r j ≤ popScore θ r jstar) :
    ∀ j, j ≠ jstar →
      popGain θ r j + (κ / 16) * popScore θ r jstar ≤ popGain θ r jstar := by
  classical
  intro j hj
  have hle : popScore θ r j ≤ popScore θ r jstar := hmax j
  have hneq : θ j ^ 2 * (1/4:ℝ) ^ (r j) ≠ θ jstar ^ 2 * (1/4:ℝ) ^ (r jstar) :=
    hties j jstar hj (r j) (r jstar)
  have hlt : popScore θ r j < popScore θ r jstar := lt_of_le_of_ne hle hneq
  have hgap := hnr j jstar hj (r j) (r jstar) hneq
  have habs : |θ j ^ 2 * (1/4:ℝ) ^ (r j) - θ jstar ^ 2 * (1/4:ℝ) ^ (r jstar)|
      = popScore θ r jstar - popScore θ r j := by
    rw [abs_of_nonpos (by unfold popScore at hlt; linarith)]
    unfold popScore
    ring
  have hmaxeq : max (θ j ^ 2 * (1/4:ℝ) ^ (r j)) (θ jstar ^ 2 * (1/4:ℝ) ^ (r jstar))
      = popScore θ r jstar := by
    unfold popScore at hlt ⊢
    exact max_eq_right hlt.le
  rw [habs, hmaxeq] at hgap
  unfold popGain
  linarith

/-- **TARGET 3 (cellwise).**  At every dyadic cell the population CART gain has
a maximizer `jstar`, and every other coordinate is behind by at least
`(κ/16) · max_j θ_j² 4^(−r_j)`. -/
theorem derived_margin (hp : 0 < p) (θ : Fin p → ℝ) (κ : ℝ)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ) (r : Fin p → ℕ) :
    ∃ jstar : Fin p, (∀ j, popScore θ r j ≤ popScore θ r jstar) ∧
      ∀ j, j ≠ jstar →
        popGain θ r j + (κ / 16) * popScore θ r jstar ≤ popGain θ r jstar := by
  classical
  have hne : (univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨jstar, -, hmax⟩ := Finset.exists_max_image univ (fun j => popScore θ r j) hne
  exact ⟨jstar, fun j => hmax j (Finset.mem_univ _),
    margin_of_maximizer θ κ hnr hties r jstar (fun j => hmax j (Finset.mem_univ _))⟩

/-- Some coordinate has been split at most `⌊D/p⌋` times at depth `D`. -/
lemma exists_small_count (hp : 0 < p) (r : Fin p → ℕ) (D : ℕ) (hD : ∑ j, r j ≤ D) :
    ∃ j : Fin p, r j ≤ D / p := by
  by_contra hcon
  push_neg at hcon
  have hle : ∑ _j : Fin p, (D / p + 1) ≤ ∑ j, r j :=
    Finset.sum_le_sum fun j _ => hcon j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hdm := Nat.div_add_mod D p
  have hmod : D % p < p := Nat.mod_lt _ hp
  have hexp : p * (D / p + 1) = p * (D / p) + p := by ring
  omega

/-- **TARGET 3 (depth-uniform).**  For every cell of total depth at most `D`,
the winner–runner-up gap of the population CART gains is at least
`(κ θ_min² / 16) · 4^(−⌊D/p⌋)`. -/
theorem depth_uniform_margin_of_maximizer (hp : 0 < p) (θ : Fin p → ℝ) (κ tmin : ℝ)
    (hκ : 0 ≤ κ) (hbelow : ∀ j, tmin ≤ θ j ^ 2)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (D : ℕ) (r : Fin p → ℕ) (hD : ∑ j, r j ≤ D) (jstar : Fin p)
    (hmax : ∀ j, popScore θ r j ≤ popScore θ r jstar) :
    ∀ j, j ≠ jstar →
      popGain θ r j + (κ * tmin / 16) * (1/4 : ℝ) ^ (D / p) ≤ popGain θ r jstar := by
  have hmargin := margin_of_maximizer θ κ hnr hties r jstar hmax
  obtain ⟨j0, hj0⟩ := exists_small_count hp r D hD
  intro j hj
  have h1 : (1/4 : ℝ) ^ (D / p) ≤ (1/4 : ℝ) ^ (r j0) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj0
  have h2 : tmin * (1/4 : ℝ) ^ (D / p) ≤ popScore θ r j0 := by
    unfold popScore
    have hnn : (0:ℝ) ≤ (1/4:ℝ) ^ (D / p) := by positivity
    calc tmin * (1/4 : ℝ) ^ (D / p) ≤ θ j0 ^ 2 * (1/4:ℝ) ^ (D / p) :=
          mul_le_mul_of_nonneg_right (hbelow j0) hnn
      _ ≤ θ j0 ^ 2 * (1/4:ℝ) ^ (r j0) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h3 : tmin * (1/4 : ℝ) ^ (D / p) ≤ popScore θ r jstar := le_trans h2 (hmax j0)
  clear h2
  have h4 := hmargin j hj
  have h5 : (κ * tmin / 16) * (1/4 : ℝ) ^ (D / p) ≤ (κ / 16) * popScore θ r jstar := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ κ / 16)
    calc (κ * tmin / 16) * (1/4 : ℝ) ^ (D / p)
        = (κ / 16) * (tmin * (1/4 : ℝ) ^ (D / p)) := by ring
      _ ≤ (κ / 16) * popScore θ r jstar := this
  linarith

/-- **TARGET 3 (depth-uniform).**  For every cell of total depth at most `D`,
the winner–runner-up gap of the population CART gains is at least
`(κ θ_min² / 16) · 4^(−⌊D/p⌋)`. -/
theorem depth_uniform_margin (hp : 0 < p) (θ : Fin p → ℝ) (κ tmin : ℝ)
    (hκ : 0 ≤ κ) (hbelow : ∀ j, tmin ≤ θ j ^ 2)
    (hnr : NonResonant p θ κ) (hties : NoTies p θ)
    (D : ℕ) (r : Fin p → ℕ) (hD : ∑ j, r j ≤ D) :
    ∃ jstar : Fin p, ∀ j, j ≠ jstar →
      popGain θ r j + (κ * tmin / 16) * (1/4 : ℝ) ^ (D / p) ≤ popGain θ r jstar := by
  classical
  have hne : (univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨jstar, -, hmax⟩ := Finset.exists_max_image univ (fun j => popScore θ r j) hne
  exact ⟨jstar, depth_uniform_margin_of_maximizer hp θ κ tmin hκ hbelow hnr hties D r hD jstar
    (fun j => hmax j (Finset.mem_univ _))⟩

end DerivedMargin

section NonVacuity

/-- The coefficient vector `θ = (1, √2)`. -/
noncomputable def theta2 : Fin 2 → ℝ := ![1, Real.sqrt 2]

@[simp] lemma theta2_sq_zero : theta2 0 ^ 2 = 1 := by simp [theta2]

@[simp] lemma theta2_sq_one : theta2 1 ^ 2 = 2 := by
  simp [theta2]

lemma theta2_ne_zero : ∀ j, theta2 j ≠ 0 := by
  intro j
  fin_cases j <;> simp [theta2]

/-- Key arithmetic fact: `4^(−r)` and `2 · 4^(−s)` are never equal and are
always separated by half of their maximum. -/
lemma one_two_separated (r s : ℕ) :
    (1 : ℝ) * (1/4:ℝ) ^ r ≠ 2 * (1/4:ℝ) ^ s ∧
      (1/2 : ℝ) * max ((1:ℝ) * (1/4:ℝ) ^ r) (2 * (1/4:ℝ) ^ s)
        ≤ |(1:ℝ) * (1/4:ℝ) ^ r - 2 * (1/4:ℝ) ^ s| := by
  rcases le_total r s with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hr : (0:ℝ) < (1/4:ℝ) ^ r := by positivity
    rw [pow_add]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_zero]
      constructor
      · intro hc; nlinarith
      · rw [max_eq_right (by nlinarith), abs_of_nonpos (by nlinarith)]
        nlinarith
    · have hk4 : (1/4:ℝ) ^ k ≤ 1/4 := by
        calc (1/4:ℝ) ^ k ≤ (1/4:ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
          _ = 1/4 := by norm_num
      have hkpos : (0:ℝ) < (1/4:ℝ) ^ k := by positivity
      constructor
      · intro hc; nlinarith
      · rw [max_eq_left (by nlinarith), abs_of_nonneg (by nlinarith)]
        nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hs : (0:ℝ) < (1/4:ℝ) ^ s := by positivity
    rw [pow_add]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_zero]
      constructor
      · intro hc; nlinarith
      · rw [max_eq_right (by nlinarith), abs_of_nonpos (by nlinarith)]
        nlinarith
    · have hk4 : (1/4:ℝ) ^ k ≤ 1/4 := by
        calc (1/4:ℝ) ^ k ≤ (1/4:ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
          _ = 1/4 := by norm_num
      have hkpos : (0:ℝ) < (1/4:ℝ) ^ k := by positivity
      constructor
      · intro hc; nlinarith
      · rw [max_eq_right (by nlinarith), abs_of_nonpos (by nlinarith)]
        nlinarith

/-- `θ = (1, √2)` has no resonances at all. -/
theorem theta2_noTies : NoTies 2 theta2 := by
  intro i j hij r s
  fin_cases i <;> fin_cases j <;> simp_all
  · have := (one_two_separated r s).1
    simpa using this
  · have := (one_two_separated s r).1
    intro hc
    exact this (by simpa using hc.symm)

/-- `θ = (1, √2)` is non-resonant with `κ = 1/2`: the primitive hypothesis of
Target 3 is satisfiable. -/
theorem theta2_nonResonant : NonResonant 2 theta2 (1/2) := by
  intro i j hij r s _
  fin_cases i <;> fin_cases j <;> simp_all
  · have := (one_two_separated r s).2
    simpa using this
  · have h := (one_two_separated s r).2
    rw [max_comm, abs_sub_comm] at h
    simpa using h

end NonVacuity

section TieCounterexample

/-- With `θ = (1,1)` the two population scores coincide at the root, so the
genericity condition `NoTies` fails: exact resonance really can occur. -/
theorem tied_coefficients_break_noTies :
    ∃ θ : Fin 2 → ℝ, (∀ j, θ j ≠ 0) ∧
      popScore θ (fun _ => 0) 0 = popScore θ (fun _ => 0) 1 ∧ ¬ NoTies 2 θ := by
  refine ⟨![1, 1], ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp
  · simp [popScore]
  · intro h
    exact h 0 1 (by decide) 0 0 (by norm_num)

/-- **The tie case is a genuine counterexample, not a tie-breaking nuisance.**

If two candidate splits have exactly equal population scores then, for every
`η > 0`, there are two response configurations whose empirical scores are
within `η` of the population scores and whose *unique* maximizers are different
coordinates.  A deterministic tie-breaking rule fixes the *population* winner
but cannot make the *empirical* winner stable, so the response-stability chain
of Target 4 genuinely needs `NoTies`. -/
theorem tie_breaks_are_not_enough (η : ℝ) (hη : 0 < η) :
    ∃ S S' S'' : Fin 2 → ℝ,
      S 0 = S 1 ∧
      (∀ i, |S' i - S i| ≤ η) ∧ (∀ i, |S'' i - S i| ≤ η) ∧
      (∀ i, i ≠ 0 → S' i < S' 0) ∧ (∀ i, i ≠ 1 → S'' i < S'' 1) := by
  refine ⟨![0, 0], ![η, 0], ![0, η], by simp, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [abs_of_pos hη, hη.le]
  · intro i; fin_cases i <;> simp [abs_of_pos hη, hη.le]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simpa using hη
  · intro i hi
    fin_cases i
    · simpa using hη
    · exact absurd rfl hi

end TieCounterexample

end BRTC.CART.RML
