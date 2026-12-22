/- Exercise 1.3 (stretch): unpacking and repacking "there exists" -/

module

import Mathlib

/- Worked example (from the demo) -/

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m) := by
  unfold Even at *
  obtain ⟨rn, hrn⟩ := hn -- rn is the witness, hrn : n = rn + rn
  obtain ⟨rm, hrm⟩ := hm
  use rn + rm
  rw [hrn, hrm]
  ring

/- Exercises: replace each `sorry` with a proof -/

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  sorry

example {n : ℕ} (hn : Even n) : Even (3 * n) := by
  sorry

example {n m : ℕ} (hn : Even n) : Even (n * m) := by
  sorry
