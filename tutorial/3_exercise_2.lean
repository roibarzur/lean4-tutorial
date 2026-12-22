/- Exercise 3.2: tactics that finish a goal in one step -/

module

import Mathlib

/- Worked examples -/

-- `ring` proves equalities that follow from the rules of arithmetic.
example (a b : ℕ) : (a + b) * 2 = 2 * a + 2 * b := by
  ring

-- `linarith` proves linear inequalities from the hypotheses.
example (x : ℝ) (h : x > 2) : x + 1 > 3 := by
  linarith

-- `positivity` proves that an expression is positive or nonnegative.
example (x : ℝ) : x ^ 2 + 1 > 0 := by
  positivity

-- `norm_num` proves facts about concrete numbers.
example : (7 : ℝ) / 2 > 3 := by
  norm_num

/- Exercises: each goal is closed by one of the four tactics above -/

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  sorry

example : (3 : ℝ) / 4 + 1 / 4 = 1 := by
  sorry

example (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  sorry

example (x y z : ℝ) (h₁ : x ≤ y) (h₂ : y < z) : x < z := by
  sorry

example (n : ℕ) : n * (n + 1) = n ^ 2 + n := by
  sorry

example : (2 : ℕ) ^ 10 = 1024 := by
  sorry
