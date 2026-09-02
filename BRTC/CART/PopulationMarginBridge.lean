import Mathlib
import BRTC.CART.ArgmaxStability
import BRTC.CART.BoundedScoreWobble

/-!
# From a population split margin to an empirical margin dominating the wobble

This module contains the deterministic bridge between

* **(A1)** a *population* margin `Γ_A ≥ γ` at a trunk node,
* **(A2)** a *uniform* empirical deviation `|Ĝ_A(s) − G_A(s)| ≤ γ/4`,
* **(A3)** the proved one-response score wobble `η_A ≤ 12 B²/N_A`,

and the hypothesis actually needed by the argmax-stability lemma
(`BRTC.CART.ArgmaxStability`), namely the *empirical* strict margin

  `Ĝ_A(s) + 2 η_A < Ĝ_A(ŝ_A)`  for every competitor `s`.

## Constants (verified, not guessed)

1. `empirical_margin_of_population_gap`: population gap `γ` and uniform
   deviation `ε` give the empirical gap `γ − 2ε`; at `ε = γ/4` this is `γ/2`.
   Both `ε`'s are needed: one for the winner, one for the competitor.  This is
   sharp: with `Ĝ(s*) = G(s*) − ε` and `Ĝ(s) = G(s) + ε` the empirical gap is
   exactly `γ − 2ε`.
2. `population_argmax_is_empirical_argmax`: as soon as `2ε < γ`, the population
   maximizer is the strict empirical maximizer, so a deterministic tie-breaking
   rule cannot select anything else, and no tie can occur.
3. `two_wobble_lt_half_gamma`: `2 η_A ≤ 24 B²/N_A ≤ 24 B²/k < γ/2` **iff**
   `48 B²/k < γ` (for `B ≠ 0`).  So the inequality proposed in (A3),

     `48 B_n² / k_n < γ_n`,

   is **correct** and is exactly what the argument needs: the factor `48`
   decomposes as `2 (wobble on each side) × 12 (the proved wobble constant) ×
   2 (because concentration at γ/4 leaves only γ/2 of the population margin)`.
   Using the wobble bound `12 B²/N` with `N > k` is what turns `N` into `k`.
4. `empirical_trunk_margin_gt_two_wobble`: the combination, which is exactly the
   hypothesis `hmargin` of `cart_path_stable_of_nodewise_margin`.

Nothing probabilistic happens here; (A1) and (A2) enter as explicit
hypotheses.
-/

namespace BRTC.CART

section MarginBridge

variable {split : Type*}

/-- **Population gap ⇒ empirical gap.**

If every empirical score is within `ε` of its population value and the
population maximizer `sStar` beats every competitor by at least `γ`, then it
beats every competitor empirically by at least `γ − 2 ε`. -/
theorem empirical_margin_of_population_gap
    (G Ghat : split → ℝ) (sStar : split) (γ ε : ℝ)
    (hdev : ∀ s, |Ghat s - G s| ≤ ε)
    (hgap : ∀ s, s ≠ sStar → G s + γ ≤ G sStar) :
    ∀ s, s ≠ sStar → Ghat s + (γ - 2 * ε) ≤ Ghat sStar := by
  intro s hs
  have h1 : Ghat s - G s ≤ ε := (abs_le.mp (hdev s)).2
  have h2 : -ε ≤ Ghat sStar - G sStar := (abs_le.mp (hdev sStar)).1
  have h3 := hgap s hs
  linarith

/-- At the deviation level `ε = γ/4` the empirical margin is at least `γ/2`. -/
theorem empirical_margin_quarter_deviation
    (G Ghat : split → ℝ) (sStar : split) (γ : ℝ)
    (hdev : ∀ s, |Ghat s - G s| ≤ γ / 4)
    (hgap : ∀ s, s ≠ sStar → G s + γ ≤ G sStar) :
    ∀ s, s ≠ sStar → Ghat s + γ / 2 ≤ Ghat sStar := by
  intro s hs
  have := empirical_margin_of_population_gap G Ghat sStar γ (γ / 4) hdev hgap s hs
  linarith

/-- **No empirical ties, and tie-breaking is irrelevant.**

If `2 ε < γ` then the population maximizer is the *strict* empirical maximizer,
so every deterministic selection rule that returns an empirical maximizer
returns `sStar`. -/
theorem population_argmax_is_empirical_argmax
    (G Ghat : split → ℝ) (sStar chosen : split) (γ ε : ℝ)
    (hεγ : 2 * ε < γ)
    (hdev : ∀ s, |Ghat s - G s| ≤ ε)
    (hgap : ∀ s, s ≠ sStar → G s + γ ≤ G sStar)
    (hchosen : ∀ s, Ghat s ≤ Ghat chosen) :
    chosen = sStar := by
  by_contra hne
  have h := empirical_margin_of_population_gap G Ghat sStar γ ε hdev hgap chosen hne
  have := hchosen sStar
  linarith

end MarginBridge

section Constants

/-- **The constant `48` of (A3) is correct.**

On a trunk node (`k ≤ N`) with one-response wobble bounded by the proved value
`12 B²/N`, the condition `48 B²/k < γ` implies `2 η < γ/2`: twice the
perturbation is strictly dominated by the empirical margin `γ/2` produced by
`empirical_margin_quarter_deviation`. -/
theorem two_wobble_lt_half_gamma
    (B γ η : ℝ) (k N : ℕ)
    (hk : 0 < k) (hkN : (k : ℝ) ≤ (N : ℝ))
    (hη : η ≤ 12 * B ^ 2 / (N : ℝ))
    (hcond : 48 * B ^ 2 / (k : ℝ) < γ) :
    2 * η < γ / 2 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hk0 hkN
  have hstep : 12 * B ^ 2 / (N : ℝ) ≤ 12 * B ^ 2 / (k : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) hk0 hkN
  have hquarter : 12 * B ^ 2 / (k : ℝ) = (48 * B ^ 2 / (k : ℝ)) / 4 := by ring
  linarith

/-- **Empirical trunk margin dominating twice the wobble.**

Combination of (A1), (A2) and (A3): population gap `γ` at a trunk node,
uniform empirical deviation `γ/4`, proved wobble `η ≤ 12 B²/N`, trunk cutoff
`k ≤ N` and `48 B²/k < γ` give exactly the hypothesis required by
`maximizer_eq_of_stable_strict_winner`. -/
theorem empirical_trunk_margin_gt_two_wobble
    {split : Type*}
    (G Ghat : split → ℝ) (sStar : split) (γ B η : ℝ) (k N : ℕ)
    (hk : 0 < k) (hkN : (k : ℝ) ≤ (N : ℝ))
    (hη : η ≤ 12 * B ^ 2 / (N : ℝ))
    (hcond : 48 * B ^ 2 / (k : ℝ) < γ)
    (hdev : ∀ s, |Ghat s - G s| ≤ γ / 4)
    (hgap : ∀ s, s ≠ sStar → G s + γ ≤ G sStar) :
    ∀ s, s ≠ sStar → Ghat s + 2 * η < Ghat sStar := by
  intro s hs
  have hmargin := empirical_margin_quarter_deviation G Ghat sStar γ hdev hgap s hs
  have hwob := two_wobble_lt_half_gamma B γ η k N hk hkN hη hcond
  linarith

/-- The same conclusion phrased for the split actually selected by a
deterministic rule: under the hypotheses above the selected split *is* the
population maximizer, and it beats every competitor by more than `2 η`. -/
theorem empirical_trunk_margin_gt_two_wobble_chosen
    {split : Type*}
    (G Ghat : split → ℝ) (sStar chosen : split) (γ B η : ℝ) (k N : ℕ)
    (hk : 0 < k) (hkN : (k : ℝ) ≤ (N : ℝ))
    (hη : η ≤ 12 * B ^ 2 / (N : ℝ))
    (hcond : 48 * B ^ 2 / (k : ℝ) < γ)
    (hdev : ∀ s, |Ghat s - G s| ≤ γ / 4)
    (hgap : ∀ s, s ≠ sStar → G s + γ ≤ G sStar)
    (hchosen : ∀ s, Ghat s ≤ Ghat chosen) :
    chosen = sStar ∧ ∀ s, s ≠ chosen → Ghat s + 2 * η < Ghat chosen := by
  have hγpos : 0 < γ := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have : 0 ≤ 48 * B ^ 2 / (k : ℝ) := by positivity
    linarith [hcond]
  have heq : chosen = sStar :=
    population_argmax_is_empirical_argmax G Ghat sStar chosen γ (γ / 4)
      (by linarith) hdev hgap hchosen
  refine ⟨heq, ?_⟩
  subst heq
  exact empirical_trunk_margin_gt_two_wobble G Ghat chosen γ B η k N hk hkN hη
    hcond hdev hgap

end Constants

#print axioms empirical_margin_of_population_gap
#print axioms empirical_margin_quarter_deviation
#print axioms population_argmax_is_empirical_argmax
#print axioms two_wobble_lt_half_gamma
#print axioms empirical_trunk_margin_gt_two_wobble
#print axioms empirical_trunk_margin_gt_two_wobble_chosen

end BRTC.CART
