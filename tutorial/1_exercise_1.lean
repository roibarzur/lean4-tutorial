/- Exercise 1.1: rewriting with `rw`, finishing with `ring` -/

module

import Mathlib

/- From the demo -/

example (n m rn rm : ℕ) (hrn : n = rn + rn) (hrm : m = rm + rm) :
    n + m = rn + rm + (rn + rm) := by
  -- `rw [h]` uses an equation `h : a = b` to replace `a` by `b` in the goal.
  -- Here it replaces n by rn + rn, and then m by rm + rm
  rw [hrn, hrm]

  -- `ring` proves an equality that follows from the rules of arithmetic
  ring

/- Exercises: replace each `sorry` with a proof -/

example (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a = c := by
  sorry

example (n k : ℕ) (h : n = 2 * k) : n + n = 4 * k := by
  sorry
