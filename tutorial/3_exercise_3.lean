/- Exercise 3.3: `positivity`, and splitting an "or" into cases -/

module

import Mathlib

/- From the demo -/

-- `positivity` proves that an expression is positive or nonnegative.
-- `(↑m : ℝ)` is the natural number m seen as a real number
example (m n : ℕ) : (↑m : ℝ) / ↑n ≥ 0 := by
  positivity

example (p n g : ℕ) (h1 : 1 ∣ n) (hp : p ∣ n) (h : g = 1 ∨ g = p) : g ∣ n := by
  -- `rcases` splits an "or" hypothesis into two cases, one goal for each.
  -- In both cases the fact we get is called hg
  rcases h with (hg | hg)

  -- First case: hg : g = 1
  · rw [hg]
    exact h1

  -- Second case: hg : g = p
  · rw [hg]
    exact hp

/- Exercises: replace each `sorry` with a proof -/

example (p : ℕ) : (↑p : ℝ) ≥ 0 := by
  sorry

example (p g : ℕ) (hp : p > 0) (h : g = 1 ∨ g = p) : g > 0 := by
  sorry
