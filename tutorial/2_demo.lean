/- Part 2: a demo, followed by exercises 2.1, 2.2 and 2.3 -/

module

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set


/- ============================================================================
   Demo: there are infinitely many primes
   ============================================================================ -/

#check Nat.Prime 3

theorem infinite_primes :
  ∀ (n : ℕ),
  ∃ (p : ℕ), Nat.Prime p ∧ p > n
  := by
    -- Introduce n
    intro n

    -- Construct a new prime
    set p : ℕ := Nat.minFac (n.factorial + 1)

    -- Show p is prime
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

    -- But it also divides n! + 1
    have h2 : p ∣ n.factorial + 1 := Nat.minFac_dvd _

    -- So p divides 1
    have : p ∣ 1 := (Nat.dvd_add_right h1).mp h2

    -- But it is impossible for a prime to divide 1
    have : ¬ p ∣ 1 := hp.not_dvd_one

    contradiction



/- ============================================================================
   Exercise 2.1: `intro`, `use`, `have` and `linarith`
   ============================================================================ -/

/- Reminder from the demo -/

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



/- ============================================================================
   Exercise 2.2: proof by contradiction
   ============================================================================ -/

/- Reminder from the demo -/

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n.factorial) (h2 : p ∣ n.factorial + 1) :
    p > n := by
  -- `by_contra!` assumes the opposite of the goal: h : p ≤ n.
  -- The goal becomes `False`, so we now look for a contradiction
  by_contra! h

  -- p divides both n! and n! + 1, so it divides 1
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp h2

  -- But a prime does not divide 1
  have : ¬ p ∣ 1 := hp.not_dvd_one

  -- `contradiction` closes any goal when two hypotheses contradict each other
  contradiction


/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) (hp : p) (hnp : ¬ p) : q := by
  sorry

example (a b : ℕ) (h : a ≤ b) : ¬ b < a := by
  sorry



/- ============================================================================
   Exercise 2.3: using the theorem and the library lemmas from the demo
   ============================================================================ -/

/- Reminder from the demo -/

-- `infinite_primes` is proved in the demo, so it can be used like any library lemma:
-- `apply infinite_primes` proves a goal of the same shape, for any n.
-- The last three lines of its proof are a pattern worth reusing:
-- derive a fact, derive its opposite, then `contradiction`


/- Exercises: replace each `sorry` with a proof -/

example : ∃ (p : ℕ), Nat.Prime p ∧ p > 100 := by
  sorry

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n) (h2 : p ∣ n + 1) : False := by
  sorry
