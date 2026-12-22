/- Exercise 1.3: using lemmas that are already proved -/

module

import Mathlib

/- The two lemmas from the demo -/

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

/- Worked examples -/

-- A lemma is a function: give it proofs of its hypotheses and it returns a proof of its conclusion.
example : Even 4 := by
  exact even_of_even_add_even even_two' even_two'

-- `apply` works backwards: the hypotheses of the lemma become the new goals.
example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  apply even_of_even_add_even
  · exact hn
  · exact even_two'

/- Exercises: prove each statement using the two lemmas from the demo, without unfolding `Even` -/

example : Even 6 := by
  sorry

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m + 2) := by
  sorry
