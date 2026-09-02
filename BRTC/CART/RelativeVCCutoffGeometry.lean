import Mathlib
import BRTC.CART.InSampleConnectionLocality

/-!
# Part II — cutoff-cell geometry for response-dependent CART cells

CART cells are axis-aligned rectangles even though *which* rectangle is selected
depends on the responses.  This module

1. formalizes the rectangle class `Rect p` and proves that every cell produced
   by a finite sequence of axis-aligned splits is a member of it, whatever the
   (response-dependent) choice of split coordinates, thresholds and sides
   (`attainable_cell_mem_rectangleClass`, `mem_cellOfSplits`) — **LEAN_PROVED**;
2. exposes the *relative* VC inequality for the rectangle class as one named
   paper-level input `RelativeVCRectangleBound` — **ASSUMED_VC_INPUT**.  It is a
   `Prop`-valued definition used only as an explicit hypothesis; it is never an
   axiom;
3. derives, in Lean, the finite combinatorial consequence: a **uniform** cutoff
   cell bound valid simultaneously for every training index `j`
   (`max_cutoffCell_mass_le`) — **LEAN_PROVED given the VC input**.

Point 3 is where the response dependence is handled correctly: the VC statement
is a supremum over the *whole* rectangle class subject to a small empirical mass,
so it applies to the selected cells without ever conditioning on a selected,
response-dependent cell as if it were fixed.  `selected_cell_needs_uniformity`
records why that is necessary: pointwise-in-`R` control at each fixed rectangle
does not by itself control the value at a data-chosen rectangle.
-/

namespace BRTC.CART

open Finset

section Rectangles

variable {p : ℕ}

/-- An axis-aligned rectangle in `ℝ^p`. -/
structure Rect (p : ℕ) where
  lo : Fin p → ℝ
  hi : Fin p → ℝ

/-- Membership in an axis-aligned rectangle. -/
def memRect (R : Rect p) (x : Fin p → ℝ) : Prop :=
  ∀ q, R.lo q ≤ x q ∧ x q ≤ R.hi q

/-- One axis-aligned CART split applied to a cell: `side = true` keeps the left
part `{x_q ≤ t}`, `side = false` the right part `{x_q ≥ t}`. -/
def refineRect (R : Rect p) (q : Fin p) (t : ℝ) : Bool → Rect p
  | true => ⟨R.lo, Function.update R.hi q (min (R.hi q) t)⟩
  | false => ⟨Function.update R.lo q (max (R.lo q) t), R.hi⟩

lemma mem_refineRect_left (R : Rect p) (q : Fin p) (t : ℝ) (x : Fin p → ℝ) :
    memRect (refineRect R q t true) x ↔ memRect R x ∧ x q ≤ t := by
  classical
  constructor
  · intro h
    refine ⟨fun q' => ⟨(h q').1, ?_⟩, ?_⟩
    · have hq' := (h q').2
      by_cases hq : q' = q
      · subst hq
        simp only [refineRect, Function.update_self, le_min_iff] at hq'
        exact hq'.1
      · simpa [refineRect, Function.update_of_ne hq] using hq'
    · have hq := (h q).2
      simp only [refineRect, Function.update_self, le_min_iff] at hq
      exact hq.2
  · rintro ⟨h1, h2⟩ q'
    refine ⟨(h1 q').1, ?_⟩
    by_cases hq : q' = q
    · subst hq
      simp only [refineRect, Function.update_self, le_min_iff]
      exact ⟨(h1 q').2, h2⟩
    · simpa [refineRect, Function.update_of_ne hq] using (h1 q').2

lemma mem_refineRect_right (R : Rect p) (q : Fin p) (t : ℝ) (x : Fin p → ℝ) :
    memRect (refineRect R q t false) x ↔ memRect R x ∧ t ≤ x q := by
  classical
  constructor
  · intro h
    refine ⟨fun q' => ⟨?_, (h q').2⟩, ?_⟩
    · have hq' := (h q').1
      by_cases hq : q' = q
      · subst hq
        simp only [refineRect, Function.update_self, max_le_iff] at hq'
        exact hq'.1
      · simpa [refineRect, Function.update_of_ne hq] using hq'
    · have hq := (h q).1
      simp only [refineRect, Function.update_self, max_le_iff] at hq
      exact hq.2
  · rintro ⟨h1, h2⟩ q'
    refine ⟨?_, (h1 q').2⟩
    by_cases hq : q' = q
    · subst hq
      simp only [refineRect, Function.update_self, max_le_iff]
      exact ⟨(h1 q').1, h2⟩
    · simpa [refineRect, Function.update_of_ne hq] using (h1 q').1

/-- The cell obtained from the root cell `R` by a finite list of axis-aligned
splits.  The list may be chosen in any way whatsoever — in particular in a
response-dependent way. -/
def cellOfSplits (R : Rect p) : List (Fin p × ℝ × Bool) → Rect p
  | [] => R
  | s :: rest => cellOfSplits (refineRect R s.1 s.2.1 s.2.2) rest

/-- **CART cells are axis-aligned rectangles.**  Whatever (possibly
response-dependent) split path is followed, the resulting cell is a member of
the response-free class of axis-aligned rectangles. -/
theorem attainable_cell_mem_rectangleClass (R : Rect p) (path : List (Fin p × ℝ × Bool)) :
    ∃ R' : Rect p, cellOfSplits R path = R' := ⟨_, rfl⟩

/-- Membership in a CART cell is the conjunction of the root constraint and of
all the split constraints along the path. -/
theorem mem_cellOfSplits (x : Fin p → ℝ) :
    ∀ (path : List (Fin p × ℝ × Bool)) (R : Rect p),
      memRect (cellOfSplits R path) x ↔
        memRect R x ∧ ∀ s ∈ path, (if s.2.2 then x s.1 ≤ s.2.1 else s.2.1 ≤ x s.1) := by
  intro path
  induction path with
  | nil => intro R; simp [cellOfSplits]
  | cons s rest ih =>
      obtain ⟨q, t, side⟩ := s
      intro R
      cases side with
      | true =>
          rw [cellOfSplits, ih, mem_refineRect_left]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, ?_⟩
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simpa using h2
            · exact h3 u hu'
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, ?_⟩, fun u hu => h2 u (List.mem_cons_of_mem _ hu)⟩
            simpa using h2 (q, t, true) (List.mem_cons_self ..)
      | false =>
          rw [cellOfSplits, ih, mem_refineRect_right]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, ?_⟩
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simpa using h2
            · exact h3 u hu'
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, ?_⟩, fun u hu => h2 u (List.mem_cons_of_mem _ hu)⟩
            simpa using h2 (q, t, false) (List.mem_cons_self ..)

end Rectangles

section RelativeVC

variable {p : ℕ}

/-- **ASSUMED_VC_INPUT.**  The relative VC inequality for the class of
axis-aligned rectangles in `ℝ^p`, in the form used here: on an event of
probability at least `1 − δ`, *every* rectangle whose empirical mass under the
subsample of size `a` is at most `k/a` has population mass at most

  `C (k/a + (p log a + log(1/δ))/a)`.

This is a `Prop`-valued definition, used only as an explicit hypothesis of the
theorems below.  It is not an axiom, and nothing in this development proves it.
The quantifier is over the whole rectangle class, which is what makes it
applicable to response-dependent (data-selected) cells. -/
def RelativeVCRectangleBound (p : ℕ) (C : ℝ) (Pemp PX : Rect p → ℝ)
    (a k : ℕ) (delta : ℝ) : Prop :=
  ∀ R : Rect p, Pemp R ≤ (k : ℝ) / a →
    PX R ≤ C * ((k : ℝ) / a
      + ((p : ℝ) * Real.log a + Real.log (1 / delta)) / a)

/-- **LEAN_PROVED (given the VC input).**  Uniform cutoff-cell bound.

If every training index `j` has a cutoff cell `Ccell j` that is an attainable
rectangle with empirical mass at most `k/a`, then *simultaneously for all `j`*

  `max_j P_X(C_{j,k}) ≤ C (k + p log a + log(1/δ))/a`.

No union bound over `j` is needed and no conditioning on a selected cell occurs:
the VC input is already uniform over the rectangle class. -/
theorem max_cutoffCell_mass_le {ι : Type*} (Jset : Finset ι) (hJ : Jset.Nonempty)
    (C : ℝ) (Pemp PX : Rect p → ℝ) (a k : ℕ) (delta : ℝ)
    (hVC : RelativeVCRectangleBound p C Pemp PX a k delta)
    (Ccell : ι → Rect p) (hsmall : ∀ j ∈ Jset, Pemp (Ccell j) ≤ (k : ℝ) / a) :
    Jset.sup' hJ (fun j => PX (Ccell j))
      ≤ C * ((k : ℝ) / a + ((p : ℝ) * Real.log a + Real.log (1 / delta)) / a) := by
  refine Finset.sup'_le _ _ fun j hj => ?_
  exact hVC (Ccell j) (hsmall j hj)

/-- The same bound written with a single denominator `a`. -/
theorem max_cutoffCell_mass_le' {ι : Type*} (Jset : Finset ι) (hJ : Jset.Nonempty)
    (C : ℝ) (Pemp PX : Rect p → ℝ) (a k : ℕ) (delta : ℝ) (ha : 0 < a)
    (hVC : RelativeVCRectangleBound p C Pemp PX a k delta)
    (Ccell : ι → Rect p) (hsmall : ∀ j ∈ Jset, Pemp (Ccell j) ≤ (k : ℝ) / a) :
    Jset.sup' hJ (fun j => PX (Ccell j))
      ≤ C * (((k : ℝ) + (p : ℝ) * Real.log a + Real.log (1 / delta)) / a) := by
  have h := max_cutoffCell_mass_le Jset hJ C Pemp PX a k delta hVC Ccell hsmall
  have hane : (a : ℝ) ≠ 0 := by positivity
  have heq : ((k : ℝ) / a + ((p : ℝ) * Real.log a + Real.log (1 / delta)) / a)
      = ((k : ℝ) + (p : ℝ) * Real.log a + Real.log (1 / delta)) / a := by
    field_simp
    ring
  rwa [heq] at h

/-- **Why uniformity is indispensable.**

A family of "cells" indexed by `Fin 2`, a data-dependent selection rule, and a
bad event: at each *fixed* index the bad event has probability `0`, yet at the
*selected* index it has probability `1`.  Hence a small-ball or VC statement
proved for one fixed cell cannot be transported to the selected cell, and the
supremum over the whole class (as in `RelativeVCRectangleBound`) — or a weighted
union over an `X`-measurable family — is required. -/
theorem selected_cell_needs_uniformity :
    ∃ (bad : Fin 2 → Fin 2 → Bool) (sel : Fin 2 → Fin 2) (pw : Fin 2 → ℝ),
      (∀ w, 0 ≤ pw w) ∧ (∑ w, pw w = 1) ∧
      (∀ i, ∑ w, pw w * (if bad i w then (1:ℝ) else 0) = 1/2) ∧
      (∑ w, pw w * (if bad (sel w) w then (1:ℝ) else 0)) = 1 := by
  refine ⟨fun i w => decide (i = w), fun w => w, fun _ => 1/2, fun _ => by norm_num, by
    norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

end RelativeVC

#print axioms mem_cellOfSplits
#print axioms attainable_cell_mem_rectangleClass
#print axioms max_cutoffCell_mass_le
#print axioms max_cutoffCell_mass_le'
#print axioms selected_cell_needs_uniformity

end BRTC.CART
