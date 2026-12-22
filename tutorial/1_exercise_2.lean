/- Exercise 1.2: "there exists" with `use` and `obtain` -/

module

import Mathlib

/- From the demo -/

example : Even 2 := by
  unfold Even
  use 1

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m) := by
  unfold Even at *
  obtain ⟨rn, hrn⟩ := hn
  obtain ⟨rm, hrm⟩ := hm
  use rn + rm
  rw [hrn, hrm]
  ring

/- Exercises: replace each `sorry` with a proof -/

example : Even 6 := by
  sorry

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  sorry
