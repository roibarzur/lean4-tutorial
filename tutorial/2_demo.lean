/- Part 2: a demo, followed by exercises 2.1 to 2.5 -/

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
   Exercise 2.1: "for all" with `intro`, "there exists" with `use`
   ============================================================================ -/

/- Reminder from the demo -/

example : ∀ (n : ℕ), ∃ (m : ℕ), m + 1 > n := by
  -- `intro` handles "for all": it names an arbitrary n. The goal becomes ∃ m, m + 1 > n
  intro n

  -- `use` gives the value: here m = n. The goal becomes n + 1 > n
  use n

  -- `linarith` proves goals that follow from the hypotheses by adding and comparing
  linarith


/- Exercises: replace each `sorry` with a proof -/

example : ∀ (n : ℕ), ∃ (m : ℕ), m > n := by
  sorry

example : ∀ (n : ℕ), ∃ (m : ℕ), m > 2 * n + 1 := by
  sorry



/- ============================================================================
   Exercise 2.2: adding a known fact with `have`
   ============================================================================ -/

/- Reminder from the demo -/

example (n : ℕ) : n.factorial + 1 ≠ 1 := by
  -- `have` adds a fact to the hypotheses. This one is a library lemma: n! > 0.
  -- Without a name, the new hypothesis is called `this`
  have := Nat.factorial_pos n

  -- `linarith` knows nothing about factorials, so it needed the fact above
  linarith


/- Exercises: replace each `sorry` with a proof -/

example (n : ℕ) : n.factorial + 2 ≥ 3 := by
  sorry

example (n m : ℕ) : n.factorial + m.factorial ≥ 2 := by
  sorry



/- ============================================================================
   Exercise 2.3: reaching a contradiction
   ============================================================================ -/

/- Reminder from the demo -/

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n.factorial) (h2 : p ∣ n.factorial + 1) :
    False := by
  -- p divides both n! and n! + 1, so it divides 1
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp h2

  -- But a prime does not divide 1
  have : ¬ p ∣ 1 := hp.not_dvd_one

  -- `contradiction` closes any goal when two hypotheses contradict each other
  contradiction


/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) (hp : p) (hnp : ¬ p) : q := by
  sorry

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n) (h2 : p ∣ n + 1) : p = 7 := by
  sorry



/- ============================================================================
   Exercise 2.4: proof by contradiction with `by_contra!`
   ============================================================================ -/

/- Reminder from the demo -/

example (p n : ℕ) (hp : Nat.Prime p) (h : ¬ p ∣ n.factorial) : p > n := by
  -- `by_contra!` assumes the opposite of the goal: hle : p ≤ n.
  -- The goal becomes `False`, so we now look for a contradiction
  by_contra! hle

  -- A positive number that is at most n divides n!
  have : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle

  -- This contradicts h
  contradiction


/- Exercises: replace each `sorry` with a proof -/

example (a b : ℕ) (h : ¬ a ≤ b) : a > b := by
  sorry

example (p n : ℕ) (hp : Nat.Prime p) (h1 : p ∣ n) (h2 : p ∣ n + 1) : n > 100 := by
  sorry



/- ============================================================================
   Exercise 2.5: using the theorem
   ============================================================================ -/

/- Reminder from the demo -/

-- `infinite_primes` is proved in the demo, so it can be used like any library lemma.
-- `apply` matches the goal with the statement of the theorem, for a suitable n
example : ∃ (p : ℕ), Nat.Prime p ∧ p > 5 := by
  apply infinite_primes


/- Exercises: replace each `sorry` with a proof -/

example : ∃ (p : ℕ), Nat.Prime p ∧ p > 100 := by
  sorry

example (n : ℕ) : ∃ (p : ℕ), Nat.Prime p ∧ p > n.factorial + 1 := by
  sorry
