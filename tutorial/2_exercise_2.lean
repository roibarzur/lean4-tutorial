/- Exercise 2.2: proof by contradiction -/

module

import Mathlib

/- From the demo -/

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n.factorial) (h2 : p ∣ n.factorial + 1) :
    p > n := by
  by_contra! h
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  have : ¬ p ∣ 1 := hp.not_dvd_one
  contradiction

/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) (hp : p) (hnp : ¬ p) : q := by
  sorry

example (a b : ℕ) (h : a ≤ b) : ¬ b < a := by
  sorry
