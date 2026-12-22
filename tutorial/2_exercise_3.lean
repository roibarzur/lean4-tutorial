/- Exercise 2.3: contradictions -/

module

import Mathlib

/- Worked examples -/

-- `contradiction` closes the goal when two hypotheses contradict each other.
example (p q : Prop) : p ∧ ¬ p → q := by
  intro h
  obtain ⟨hp, hnp⟩ := h
  contradiction

-- `by_contra!` assumes the opposite of the goal.
example (a b : ℕ) (h : a < b) : ¬ b ≤ a := by
  by_contra! h'
  linarith

/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) (hp : p) (hnp : ¬ p) : q := by
  sorry

example (p q : Prop) : ¬ p ∧ p → q := by
  sorry

example (n : ℕ) (h₁ : n < 3) (h₂ : n > 5) : False := by
  sorry

example (a b : ℕ) (h : a ≤ b) : ¬ b < a := by
  sorry
