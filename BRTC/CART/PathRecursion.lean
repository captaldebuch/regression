import Mathlib
import BRTC.CART.ArgmaxStability

/-!
# A deterministic path recursion

An abstract deterministic process: a state evolves by `s (t+1) = next (s t) (a t)`.
If two runs start from the same state and, at every common state before the
horizon, choose the same action, then the two runs coincide at every time up to
the horizon.

The contrapositive form supplies the deterministic covering implication needed
by `BRTC/CART/PathUnionBound.lean`: if the two runs differ at the terminal time,
there must be a time at which the states still agree but the chosen actions
differ.
-/

namespace BRTC.CART

/-- Two deterministic runs with the same initial state and matching actions at
every common state agree at all times up to `depth`. -/
theorem path_states_equal_of_actions_equal
    {state action : Type*}
    (depth : ℕ)
    (next : state → action → state)
    (s s' : ℕ → state)
    (a a' : ℕ → action)
    (hinitial : s 0 = s' 0)
    (hstep : ∀ t, t < depth →
      s (t + 1) = next (s t) (a t))
    (hstep' : ∀ t, t < depth →
      s' (t + 1) = next (s' t) (a' t))
    (haction : ∀ t, t < depth →
      s t = s' t → a t = a' t) :
    ∀ t, t ≤ depth → s t = s' t := by
  intro t
  induction t with
  | zero => intro _; exact hinitial
  | succ n ih =>
      intro hn
      have hlt : n < depth := lt_of_lt_of_le (Nat.lt_succ_self n) hn
      have hstates : s n = s' n := ih (le_of_lt hlt)
      have hact : a n = a' n := haction n hlt hstates
      rw [hstep n hlt, hstep' n hlt, hstates, hact]

/-- If the two runs end in different terminal states, some earlier time has
matching states but differing actions. -/
theorem terminal_path_change_has_action_change
    {state action : Type*}
    (depth : ℕ)
    (next : state → action → state)
    (s s' : ℕ → state)
    (a a' : ℕ → action)
    (hinitial : s 0 = s' 0)
    (hstep : ∀ t, t < depth →
      s (t + 1) = next (s t) (a t))
    (hstep' : ∀ t, t < depth →
      s' (t + 1) = next (s' t) (a' t))
    (hterminal : s depth ≠ s' depth) :
    ∃ t, t < depth ∧ s t = s' t ∧ a t ≠ a' t := by
  by_contra hcon
  push_neg at hcon
  have haction : ∀ t, t < depth → s t = s' t → a t = a' t := by
    intro t ht hst
    exact hcon t ht hst
  exact hterminal
    (path_states_equal_of_actions_equal depth next s s' a a' hinitial hstep hstep'
      haction depth le_rfl)

#print axioms path_states_equal_of_actions_equal
#print axioms terminal_path_change_has_action_change

end BRTC.CART

