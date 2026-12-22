/- Exercise 1.2: "there exists" with `use` and `obtain` -/

module

import Mathlib

/- From the demo -/

example : Even 2 := by
  -- `unfold` replaces a name by its definition: the goal becomes ∃ r, 2 = r + r
  unfold Even

  -- `use` proves a "there exists" goal by giving the value: here r = 1
  use 1

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m) := by
  -- `at *` unfolds in the hypotheses as well: hn becomes ∃ r, n = r + r
  unfold Even at *

  -- `obtain` unpacks a "there exists" hypothesis:
  -- rn is the value, and hrn : n = rn + rn is what we know about it
  obtain ⟨rn, hrn⟩ := hn
  obtain ⟨rm, hrm⟩ := hm

  -- The value we give may be built from the ones we unpacked
  use rn + rm

  -- Substitute n and m, then finish by arithmetic
  rw [hrn, hrm]
  ring

/- Exercises: replace each `sorry` with a proof -/

example : Even 6 := by
  sorry

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  sorry
