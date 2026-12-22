/- Exercise 1.2: proving "there exists" with `use` -/

module

import Mathlib

/- Worked example (from the demo) -/

example : Even 2 := by
  unfold Even -- the goal becomes: ∃ r, 2 = r + r
  use 1

/- Exercises: replace each `sorry` with a proof -/

example : Even 6 := by
  sorry

example : Even 100 := by
  sorry

example : ∃ n : ℕ, n + 3 = 10 := by
  sorry

example : ∃ n : ℕ, n * n = 49 := by
  sorry
