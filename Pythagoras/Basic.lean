import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
Copyright (c) 2026 cakraegg. All rights reserved.

Pythagoras in Lean 4: a vector proof of the Pythagorean theorem,
verified with `lake build` (Mathlib v4.36.0, Lean v4.36.0).
No `sorry`, no extra axioms beyond the standard ones
(`Classical.choice`, `Quot.sound`, `propext`).
-/

/-- The squared length of a vector `(x, y)` in the plane: `x^2 + y^2`. -/
def normSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- The dot product of two vectors in the plane: `u.1 * v.1 + u.2 * v.2`. -/
def dotProd (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Expanding the squared length of a sum: the cross term is twice the
    dot product. This is the algebraic heart of the proof. -/
theorem normSq_add (u v : ℝ × ℝ) :
    normSq (u + v) = normSq u + normSq v + 2 * dotProd u v := by
  simp only [normSq, dotProd, Prod.fst_add, Prod.snd_add]
  ring

/-- Pythagoras for vectors: if `u` and `v` are perpendicular
    (`dotProd u v = 0`), then the squared length of `u + v` is the sum
    of the squared lengths. -/
theorem pythagoras (u v : ℝ × ℝ) (h : dotProd u v = 0) :
    normSq (u + v) = normSq u + normSq v := by
  rw [normSq_add, h]
  ring

/-- The legs `(a, 0)` and `(0, b)` are perpendicular, so the squared
    length of their sum is `a^2 + b^2`. This ties the vector theorem
    back to the familiar triangle picture. -/
theorem pythagoras_legs (a b : ℝ) :
    normSq ((a, 0) + (0, b) : ℝ × ℝ) = a ^ 2 + b ^ 2 := by
  have h : dotProd ((a, 0) : ℝ × ℝ) ((0, b) : ℝ × ℝ) = 0 := by
    simp [dotProd]
  rw [pythagoras _ _ h]
  simp [normSq]

/-- Pythagoras for a right triangle: the hypotenuse, the square root of
    the squared length of the sum of the legs, satisfies
    `c ^ 2 = a ^ 2 + b ^ 2`. The leg-sum's squared length is `a ^ 2 + b ^ 2`
    by `pythagoras_legs`, and `Real.sq_sqrt` turns the square root back
    into that sum. -/
theorem pythagoras_triangle (a b : ℝ) :
    (Real.sqrt (normSq ((a, 0) + (0, b) : ℝ × ℝ))) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [pythagoras_legs]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))

#print axioms pythagoras
#print axioms pythagoras_triangle
#print axioms pythagoras_legs
