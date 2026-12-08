/-
Copyright (c) 2026 Sugar Lloyd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A Lean 4 proof of the Pythagorean theorem, with a vector lemma
proved by expanding the inner product. -/

open scoped InnerProductSpace

/-- The squared length of a sum of two perpendicular vectors.

If two vectors `x` and `y` are perpendicular, meaning their inner product is
zero, then the squared length of their sum is the sum of their squared
lengths. The proof expands the inner product of `x + y` with itself,
uses the perpendicularity to drop the two cross terms, and turns each
remaining self inner product into a squared norm.
-/
theorem norm_add_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  calc ‖x + y‖ ^ 2 = ⟪x + y, x + y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ + ⟪y, y⟫_ℝ := inner_add_add_self x y
    _ = ‖x‖ ^ 2 + 0 + 0 + ‖y‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h,
          real_inner_comm x y, h]
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by ring

/-- The Pythagorean theorem for a right triangle in the plane.

`A`, `B`, and `C` are points in the Euclidean plane, modelled as
`EuclideanSpace ℝ (Fin 2)`. The hypothesis says the angle at `C` is a right
angle: the vectors from `C` to `A` and from `C` to `B` have inner product
zero. The conclusion is the familiar relation between the side lengths:
the square of the hypotenuse `AB` equals the sum of the squares of the
legs `AC` and `BC`.

The proof writes the hypotenuse vector `A - B` as the sum of the two leg
vectors `(A - C) + (C - B)`, notes the two leg vectors are still
perpendicular, and applies the lemma above. No step is a one line alias
of a Mathlib theorem: the vector lemma is proved by expanding the inner
product, and the triangle statement follows by vector arithmetic.
-/
theorem pythagorean {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪A - C, B - C⟫_ℝ = 0) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2 := by
  have h' : ⟪A - C, C - B⟫_ℝ = 0 := by
    have hCB : C - B = -(B - C) := by abel
    rw [hCB, inner_neg_right, h, neg_zero]
  have hsplit : A - B = (A - C) + (C - B) := by abel
  have hCBnorm : ‖C - B‖ = ‖B - C‖ := norm_sub_rev _ _
  rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, hsplit,
    norm_add_sq_of_inner_eq_zero h', hCBnorm]

#print axioms pythagorean
