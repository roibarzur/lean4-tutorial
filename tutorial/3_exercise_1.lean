/- Exercise 3.1: rewriting in a hypothesis, and rewriting right to left -/

module

import Mathlib

/- From the demo -/

example (p n : ℕ) (hpn2 : p ∣ n ^ 2) (h : p ∣ n * n → p ∣ n) : p ∣ n := by
  -- `at` rewrites in a hypothesis instead of the goal.
  -- `pow_two` is the library fact n ^ 2 = n * n, so hpn2 becomes p ∣ n * n
  rw [pow_two] at hpn2

  apply h
  exact hpn2

example (p n g : ℕ) (hg : g = p) (h : g ∣ n) : p ∣ n := by
  -- `←` uses the equation from right to left: it replaces p by g in the goal
  rw [← hg]

  exact h

/- Exercises: replace each `sorry` with a proof -/

example (p n : ℕ) (hpn2 : p ∣ n ^ 2) : p ∣ n * n := by
  sorry

example (f : ℕ → ℕ) (a b : ℕ) (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
  sorry
