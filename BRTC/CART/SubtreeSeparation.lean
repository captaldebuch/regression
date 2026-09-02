import Mathlib

/-!
# Subtree separation and connection locality without stability of the in-sample leaf

A finite rooted partition tree is described here by its **terminal-leaf map**
`L : X → node`: the terminal cells are the fibres of `L`, and they form a
partition of `X` by construction.  A *cutoff cell* is a predicate `C : X → Prop`
(the cell of the cutoff node).

Two geometric properties are used, and only these:

* `LeafSubset L C` — every terminal leaf that meets `C` is contained in `C`
  ("every descendant leaf of the cutoff node is contained in `C`").  This is the
  Lean form of the requirement that the cutoff node's subtree partitions `C`.
* agreement outside `C` — the original and perturbed trees are identical outside
  the cutoff cell.

`LeafSubset` is equivalent to the separation property `SeparatedCell`
(`separatedCell_iff_leafSubset`): a point of `C` and a point outside `C` never
share a terminal leaf.

## Main theorem (Task 1)

`abs_connection_change_le_cutoff` : if `x_i ∈ C`, then

  `|1{L x = L x_i} − 1{L' x = L' x_i}| ≤ 1{x ∈ C}`.

**No stability of `L x_i` is assumed**: the terminal leaf of the in-sample point
`x_i` may change completely (the theorem is applied below in exactly that
situation, `insample_leaf_may_change_completely`).  The reason the bound holds is
purely geometric: if the independent query `x` stays outside `C`, then both
before and after the perturbation it is separated from `x_i` by the cutoff
node, so *both* connection indicators are `0`.

One cutoff cell therefore suffices whenever the perturbed tree is identical
outside `C` (the stable-trunk coupling situation).  When the two trees have
*different* cutoff cells `C` and `C'`, the exact requirement is the union:
`abs_connection_change_le_union`.

## Falsifications

* `separation_failure_falsifies_bound` — drop `LeafSubset` and the bound fails.
* `outside_change_falsifies_bound` — change a leaf label outside the affected
  subtree and the bound fails.
* `insample_leaf_may_change_completely` — the bound survives a training point
  whose leaf changes with certainty below the cutoff.
* `unbalanced_fringe_depth_ok` — nothing in the theorem refers to depth; an
  instance with arbitrarily deep, arbitrarily unbalanced fringe labels
  (`node = List Bool`) is exhibited.
-/

namespace BRTC.CART

open scoped Classical

section Separation

variable {X node : Type*}

/-- Every terminal leaf meeting the cutoff cell is contained in it. -/
def LeafSubset (L : X → node) (C : X → Prop) : Prop :=
  ∀ x z, C x → L x = L z → C z

/-- Points inside and outside the cutoff cell never share a terminal leaf. -/
def SeparatedCell (L : X → node) (C : X → Prop) : Prop :=
  ∀ x z, C x → ¬ C z → L x ≠ L z

theorem separatedCell_iff_leafSubset (L : X → node) (C : X → Prop) :
    SeparatedCell L C ↔ LeafSubset L C := by
  constructor
  · intro h x z hx hL
    by_contra hz
    exact h x z hx hz hL
  · intro h x z hx hz hL
    exact hz (h x z hx hL)

/-- **Subtree locality of the connection indicator (sharp, one cutoff cell).**

If the perturbed tree is identical outside the cutoff cell `C`, if the terminal
leaves meeting `C` stay inside `C` in both trees, and if the training endpoint
`xi` lies in `C`, then the connection indicator of an independent query `x` with
`xi` can change only when `x` itself enters `C`.

Nothing is assumed about `L xi` versus `L' xi`. -/
theorem abs_connection_change_le_cutoff (L L' : X → node) (C : X → Prop)
    (hout : ∀ x, ¬ C x → L x = L' x)
    (hsep : LeafSubset L C) (hsep' : LeafSubset L' C)
    (xi : X) (hxi : C xi) (x : X) :
    |(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)|
      ≤ if C x then (1:ℝ) else 0 := by
  by_cases hCx : C x
  · rw [if_pos hCx]
    rw [abs_le]
    constructor <;> (split <;> split <;> norm_num)
  · have h1 : L x ≠ L xi := fun h => hCx (hsep xi x hxi h.symm)
    have h2 : L' x ≠ L' xi := fun h => hCx (hsep' xi x hxi h.symm)
    rw [if_neg hCx, if_neg h1, if_neg h2]
    norm_num

/-- **Subtree locality for an arbitrary fixed endpoint.**  If the endpoint is
inside `C`, separation prevents it from connecting to a query outside `C`.  If
it is outside `C`, agreement outside `C` fixes both endpoint and query leaves.
Thus membership of the endpoint in the affected cell is not required. -/
theorem abs_connection_change_le_cutoff_any_endpoint (L L' : X → node)
    (C : X → Prop) (hout : ∀ x, ¬ C x → L x = L' x)
    (hsep : LeafSubset L C) (hsep' : LeafSubset L' C) (xi x : X) :
    |(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)|
      ≤ if C x then (1:ℝ) else 0 := by
  by_cases hxi : C xi
  · exact abs_connection_change_le_cutoff L L' C hout hsep hsep' xi hxi x
  · by_cases hx : C x
    · rw [if_pos hx, abs_le]
      constructor <;> (split <;> split <;> norm_num)
    · rw [if_neg hx, hout x hx, hout xi hxi, sub_self, abs_zero]

/-- **Union version.**  If the two trees have different cutoff cells `C` and
`C'`, agreement outside `C ∪ C'` and separation of each cell in its own tree
give the bound with the indicator of the union — and no smaller set will do in
general. -/
theorem abs_connection_change_le_union (L L' : X → node) (C C' : X → Prop)
    (hout : ∀ x, ¬ C x → ¬ C' x → L x = L' x)
    (hsep : LeafSubset L C) (hsep' : LeafSubset L' C')
    (xi : X) (hxi : C xi) (hxi' : C' xi) (x : X) :
    |(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)|
      ≤ (if C x then (1:ℝ) else 0) + (if C' x then (1:ℝ) else 0) := by
  by_cases hCx : C x
  · have h2 : (0:ℝ) ≤ if C' x then (1:ℝ) else 0 := by split <;> norm_num
    rw [if_pos hCx]
    have : |(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)| ≤ 1 := by
      rw [abs_le]; constructor <;> (split <;> split <;> norm_num)
    linarith
  · by_cases hCx' : C' x
    · have h1 : (0:ℝ) ≤ if C x then (1:ℝ) else 0 := by split <;> norm_num
      rw [if_pos hCx']
      have : |(if L x = L xi then (1:ℝ) else 0)
          - (if L' x = L' xi then (1:ℝ) else 0)| ≤ 1 := by
        rw [abs_le]; constructor <;> (split <;> split <;> norm_num)
      linarith
    · have h1 : L x ≠ L xi := fun h => hCx (hsep xi x hxi h.symm)
      have h2 : L' x ≠ L' xi := fun h => hCx' (hsep' xi x hxi' h.symm)
      rw [if_neg hCx, if_neg hCx', if_neg h1, if_neg h2]
      norm_num

end Separation

section Falsification

/-- **Separation is necessary.**  A terminal leaf straddling the cutoff cell
boundary destroys the bound: here `C = {0}`, `xi = 0`, the query `x = 1` is
outside `C`, the two trees agree outside `C`, but `x` and `xi` share a leaf
before the perturbation and not after, so the left-hand side is `1` while the
right-hand side is `0`. -/
theorem separation_failure_falsifies_bound :
    ∃ (L L' : Fin 2 → Fin 2) (C : Fin 2 → Prop) (xi x : Fin 2),
      (∀ z, ¬ C z → L z = L' z) ∧ C xi ∧ ¬ C x ∧
      ¬ LeafSubset L C ∧
      ¬ (|(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)|
          ≤ if C x then (1:ℝ) else 0) := by
  refine ⟨fun _ => 0, fun z => if z = 0 then 1 else 0, fun z => z = 0, 0, 1,
    ?_, rfl, by decide, ?_, ?_⟩
  · intro z hz
    simp [hz]
  · intro h
    have := h 0 1 rfl rfl
    simp at this
  · norm_num

/-- **A changed leaf label outside the affected subtree destroys the bound.**
Both trees separate the cutoff cell `C = {0}` correctly, but outside `C` the
perturbed tree relabels the query's leaf so that it now matches the training
point's label; the bound fails although `x ∉ C`. -/
theorem outside_change_falsifies_bound :
    ∃ (L L' : Fin 2 → Fin 2) (C : Fin 2 → Prop) (xi x : Fin 2),
      C xi ∧ ¬ C x ∧ LeafSubset L C ∧
      ¬ (∀ z, ¬ C z → L z = L' z) ∧
      ¬ (|(if L x = L xi then (1:ℝ) else 0) - (if L' x = L' xi then (1:ℝ) else 0)|
          ≤ if C x then (1:ℝ) else 0) := by
  refine ⟨fun z => if z = 0 then 0 else 1, fun _ => 0, fun z => z = 0, 0, 1,
    rfl, by decide, ?_, ?_, ?_⟩
  · intro x z hx hL
    subst hx
    simpa using hL.symm
  · intro h
    have := h 1 (by decide)
    simp at this
  · norm_num

/-- **The in-sample leaf may change with certainty.**  Here every point of the
cutoff cell `C = {0,1}` changes its terminal leaf (`L xi = 0`, `L' xi = 2`), yet
the connection-locality bound holds for every query, because the bound never
mentions stability of `L xi`. -/
theorem insample_leaf_may_change_completely :
    ∃ (L L' : Fin 3 → Fin 4) (C : Fin 3 → Prop) (xi : Fin 3),
      C xi ∧ L xi ≠ L' xi ∧ (∀ z, ¬ C z → L z = L' z) ∧
      LeafSubset L C ∧ LeafSubset L' C ∧
      (∀ x, |(if L x = L xi then (1:ℝ) else 0)
          - (if L' x = L' xi then (1:ℝ) else 0)| ≤ if C x then (1:ℝ) else 0) := by
  refine ⟨fun z => if z = 2 then 3 else 0,
    fun z => if z = 2 then 3 else if z = 0 then 2 else 1,
    fun z => z ≠ 2, 0, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro x z hx hL; revert hL hx; fin_cases x <;> fin_cases z <;> simp
  · intro x z hx hL; revert hL hx; fin_cases x <;> fin_cases z <;> simp
  · intro x; fin_cases x <;> simp

/-- **Depth plays no role.**  An instance with `node = List Bool`, i.e. terminal
leaves at arbitrary, arbitrarily unbalanced depths: the query cell sits at depth
`1` and the two cutoff-cell leaves at depths `4` and `7`, and the locality bound
still holds. -/
theorem unbalanced_fringe_depth_ok :
    ∃ (L L' : Fin 3 → List Bool) (C : Fin 3 → Prop) (xi : Fin 3),
      C xi ∧ (∀ z, ¬ C z → L z = L' z) ∧ LeafSubset L C ∧ LeafSubset L' C ∧
      (∀ x, |(if L x = L xi then (1:ℝ) else 0)
          - (if L' x = L' xi then (1:ℝ) else 0)| ≤ if C x then (1:ℝ) else 0) := by
  refine ⟨fun z => if z = 2 then [true] else if z = 0 then [false,false,false,false]
      else [false,true,true,true,true,true,true],
    fun z => if z = 2 then [true] else [false,false],
    fun z => z ≠ 2, 0, by decide, by decide, ?_, ?_, ?_⟩
  · intro x z hx hL; revert hL hx; fin_cases x <;> fin_cases z <;> simp
  · intro x z hx hL; revert hL hx; fin_cases x <;> fin_cases z <;> simp
  · intro x; fin_cases x <;> simp

end Falsification

#print axioms abs_connection_change_le_cutoff
#print axioms abs_connection_change_le_cutoff_any_endpoint
#print axioms abs_connection_change_le_union
#print axioms separatedCell_iff_leafSubset
#print axioms separation_failure_falsifies_bound
#print axioms outside_change_falsifies_bound
#print axioms insample_leaf_may_change_completely
#print axioms unbalanced_fringe_depth_ok

end BRTC.CART
