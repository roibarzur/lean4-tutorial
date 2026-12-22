/- Exercise 2.1: `intro`, `use`, `have` and `linarith` -/

module

import Mathlib

/- From the demo -/

example (n : ℕ) : n.factorial + 1 ≠ 1 := by
  -- `have` adds a fact to the hypotheses. This one is a library lemma: n! > 0.
  -- Without a name, the new hypothesis is called `this`
  have := Nat.factorial_pos n

  -- `linarith` proves goals that follow from the hypotheses by adding
  -- and comparing. It knows nothing about factorials, so it needed the fact above
  linarith

/- Exercises: replace each `sorry` with a proof -/

example : ∀ (n : ℕ), ∃ (m : ℕ), m > n := by
  sorry

example (n : ℕ) : n.factorial + 2 ≥ 3 := by
  sorry
