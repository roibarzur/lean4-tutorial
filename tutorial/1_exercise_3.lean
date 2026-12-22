/- Exercise 1.3: using lemmas that are already proved -/

module

import Mathlib

/- From the demo -/

lemma even_of_even_add_even {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m) := by
  unfold Even at *
  obtain ⟨rn, hrn⟩ := hn
  obtain ⟨rm, hrm⟩ := hm
  use rn + rm
  rw [hrn, hrm]
  ring

lemma even_two' : Even 2 := by
  unfold Even
  use 1

-- A lemma works like a function: given proofs of its hypotheses, it returns a proof
-- of its conclusion. `exact` closes the goal with such a proof.
-- Here n = 2 and m = 2, and Lean accepts 2 + 2 as 4
example : Even 4 := by
  exact even_of_even_add_even even_two' even_two'

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  -- `apply` works backwards: the goal matches the conclusion of the lemma,
  -- so it is replaced by the lemma's hypotheses, one goal for each
  apply even_of_even_add_even

  -- First goal: Even n
  · exact hn

  -- Second goal: Even 2
  · exact even_two'

/- Exercises: prove each statement using the two lemmas above, without unfolding `Even` -/

example : Even 6 := by
  sorry

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m + 2) := by
  sorry
