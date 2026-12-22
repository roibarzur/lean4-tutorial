/- Exercise 1.1: rewriting with `rw` -/

/- Worked examples -/

example (f : Nat → Nat) (k : Nat) (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  rw [h₂] -- replace k with 0
  rw [h₁] -- replace f 0 with 0

-- Several rewrites can go in one list. `←` rewrites from right to left.
example (f : Nat → Nat) (a b : Nat) (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
  rw [← h₁, h₂]

-- `at h` rewrites in a hypothesis. `Nat.zero_add` is a library lemma: 0 + n = n.
example (f : Nat → Nat) (a : Nat) (h : 0 + a = 0) : f a = f 0 := by
  rw [Nat.zero_add] at h
  rw [h]

/- Exercises: replace each `sorry` with a proof -/

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  sorry

example (f : Nat → Nat) (a b : Nat) (h₁ : b = a) (h₂ : f b = 5) : f a = 5 := by
  sorry

example (f : Nat → Nat) (a b : Nat) (h : a * 1 = b) : f a = f b := by
  sorry
