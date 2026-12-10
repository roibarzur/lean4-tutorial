/- Larger examples -/

import Mathlib.Tactic

set_option linter.unusedTactic false

#check Nat.Prime 3

open Finset

theorem infinite_primes :
  ∀ (n : ℕ),
  ∃ (p : ℕ), Nat.Prime p ∧ p > n
  := by
    -- Introduce n
    intro n

    -- Construct a new prime
    set p : ℕ := Nat.minFac (n.factorial + 1)

    -- Show p' is prime
    have hp : Nat.Prime p := by
      apply Nat.minFac_prime
      have := Nat.factorial_pos n
      linarith

    -- Provide example
    use p, hp

    -- It remains to show that p > n

    -- Assume p ≤ n
    by_contra! h

    -- Then p divides n!
    have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos h

    -- But it also divides (n+1)!
    have h2 : p ∣ n.factorial + 1 := Nat.minFac_dvd _

    -- So p divides 1
    have : p ∣ 1 := (Nat.dvd_add_right h1).mp h2

    -- But is impossible for a prime to divide 1
    have : ¬ p ∣ 1 := hp.not_dvd_one

    contradiction
