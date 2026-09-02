import Mathlib

/-!
# Stability of CART split selection under uniform score perturbations

If every score moves by at most `η`, then a candidate whose score beats all
competitors by strictly more than `2 * η` remains the strict winner, and any
maximizer of the perturbed scores must be that candidate.
-/

namespace BRTC.CART

/-- If each score is perturbed by at most `η` and `best` beats every competitor
by strictly more than `2 * η`, then `best` is still a strict winner for the
perturbed scores.

(The hypothesis `0 ≤ η` is kept as requested, though the proof does not need
it: it is implied by `hpert`.) -/
theorem strict_winner_stable_of_uniform_perturbation
    {ι : Type*} [DecidableEq ι]
    (score score' : ι → ℝ) (best : ι) (η : ℝ)
    (hη : 0 ≤ η)
    (hpert : ∀ i, |score' i - score i| ≤ η)
    (hmargin : ∀ i, i ≠ best → score i + 2 * η < score best) :
    ∀ i, i ≠ best → score' i < score' best := by
  intro i hi
  have h1 : score' i - score i ≤ η := (abs_le.mp (hpert i)).2
  have h2 : -η ≤ score' best - score best := (abs_le.mp (hpert best)).1
  have h3 := hmargin i hi
  linarith

/-- Under the same hypotheses, any maximizer of the perturbed scores equals
`best`. (Again `0 ≤ η` is not needed for the proof.) -/
theorem maximizer_eq_of_stable_strict_winner
    {ι : Type*} [DecidableEq ι]
    (score score' : ι → ℝ) (best chosen : ι) (η : ℝ)
    (hη : 0 ≤ η)
    (hpert : ∀ i, |score' i - score i| ≤ η)
    (hmargin : ∀ i, i ≠ best → score i + 2 * η < score best)
    (hchosen : ∀ i, score' i ≤ score' chosen) :
    chosen = best := by
  by_contra hne
  have hlt :=
    strict_winner_stable_of_uniform_perturbation score score' best η hη hpert hmargin
      chosen hne
  exact absurd (hchosen best) (not_le.mpr hlt)

#print axioms strict_winner_stable_of_uniform_perturbation
#print axioms maximizer_eq_of_stable_strict_winner

end BRTC.CART

