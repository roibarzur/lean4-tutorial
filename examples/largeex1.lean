/- Larger examples -/

import Mathlib.Tactic

set_option linter.unusedTactic false

#check Nat.Prime 3

theorem infinite_primes :
  ∀ (n : ℕ),
  ∃ (p : ℕ), Nat.Prime p ∧ p > n
  := by
    sorry
