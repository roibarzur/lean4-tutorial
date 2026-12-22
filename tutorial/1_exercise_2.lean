/- Exercise 1.2: "there exists" -/

module

import Mathlib

/- Worked examples (from the demo) -/

-- To prove "there exists", give the witness with `use`.
example : Even 2 := by
  unfold Even -- the goal becomes: ∃ r, 2 = r + r
  use 1

-- To use a "there exists" hypothesis, unpack it with `obtain`.
example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m) := by
  unfold Even at *
  obtain ⟨rn, hrn⟩ := hn -- rn is the witness, and hrn : n = rn + rn
  obtain ⟨rm, hrm⟩ := hm
  use rn + rm
  rw [hrn, hrm]
  ring

/- Exercises: replace each `sorry` with a proof -/

example : Even 6 := by
  sorry

example : ∃ n : ℕ, n * n = 49 := by
  sorry

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  sorry

example {n m : ℕ} (hn : Even n) : Even (n * m) := by
  sorry
