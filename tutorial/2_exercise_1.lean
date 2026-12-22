/- Exercise 2.1: `intro`, `use`, `have` and `linarith` -/

module

import Mathlib

/- From the demo -/

example (n : ℕ) : n.factorial + 1 ≠ 1 := by
  have := Nat.factorial_pos n
  linarith

/- Exercises: replace each `sorry` with a proof -/

example : ∀ (n : ℕ), ∃ (m : ℕ), m > n := by
  sorry

example (n : ℕ) : n.factorial + 2 ≥ 3 := by
  sorry
