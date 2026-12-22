/- Exercise 2.2: intermediate facts with `have`, and `linarith` -/

module

import Mathlib

/- Worked examples -/

-- `linarith` proves a linear inequality from the hypotheses.
example (a b : ℕ) (h : a ≤ b) : a < b + 1 := by
  linarith

-- `have` states an intermediate fact. Here it comes from a library lemma.
example (n : ℕ) : n.factorial + 1 > 1 := by
  have h : n.factorial > 0 := Nat.factorial_pos n
  linarith

/- Exercises: replace each `sorry` with a proof -/

example (x y : ℝ) (h₁ : x ≤ y) (h₂ : y ≤ 3) : x ≤ 5 := by
  sorry

example (a b c : ℕ) (h₁ : a < b) (h₂ : b < c) : a + 1 < c := by
  sorry

example (x : ℝ) (h : 2 * x + 1 = 7) : x = 3 := by
  sorry

-- Hint: first get `n.factorial > 0` with `have`, as in the worked example.
example (n : ℕ) : n.factorial + 2 ≥ 3 := by
  sorry
