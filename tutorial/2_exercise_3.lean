/- Exercise 2.3: using the theorem and the library lemmas from the demo -/

module

import Mathlib

/- From the demo -/

-- Once proved, the theorem can be used like any library lemma:
-- `apply infinite_primes` proves a goal of the same shape, for any n.
-- The last three lines of its proof are a pattern worth reusing:
-- derive a fact, derive its opposite, then `contradiction`
theorem infinite_primes : ∀ (n : ℕ), ∃ (p : ℕ), Nat.Prime p ∧ p > n := by
  intro n
  set p : ℕ := Nat.minFac (n.factorial + 1)
  have hp : Nat.Prime p := by
    apply Nat.minFac_prime
    have := Nat.factorial_pos n
    linarith
  use p, hp
  by_contra! h
  have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos h
  have h2 : p ∣ n.factorial + 1 := Nat.minFac_dvd _
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  have : ¬ p ∣ 1 := hp.not_dvd_one
  contradiction

/- Exercises: replace each `sorry` with a proof -/

example : ∃ (p : ℕ), Nat.Prime p ∧ p > 100 := by
  sorry

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n) (h2 : p ∣ n + 1) : False := by
  sorry
