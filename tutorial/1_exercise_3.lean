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
example : Even 4 := even_of_even_add_even even_two' even_two'

-- `apply` does the same inside a tactic proof. The hypotheses of the lemma become the new goals.
example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  apply even_of_even_add_even
  · exact hn
  · exact even_two'

/- Exercises: replace each `sorry` with a proof -/

example : Even 6 :=
  sorry

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m + 2) := by
  sorry

example (f : ℕ → ℕ) (hf : ∀ k, Even (f k)) : Even (f 1 + f 2) := by
  sorry
