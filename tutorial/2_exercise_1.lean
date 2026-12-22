/- Exercise 2.1: "implies" and "and" -/

/- Worked examples -/

-- `intro` assumes the left side of an implication. `constructor` splits an "and" goal in two.
example (p q : Prop) : p → q → p ∧ q ∧ p := by
  intro hp hq
  constructor
  · exact hp
  · constructor
    · exact hq
    · exact hp

-- `apply` uses an implication backwards: to prove `q` it is enough to prove `p`.
example (p q : Prop) (hpq : p → q) (hp : p) : q := by
  apply hpq
  exact hp

-- `obtain` unpacks an "and" hypothesis into its two parts.
example (p q : Prop) : p ∧ q → p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  exact hp

/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) : p → q → p := by
  sorry

example (p q r : Prop) : (p → q) → (q → r) → p → r := by
  sorry

example (p q : Prop) : p ∧ q → q ∧ p := by
  sorry
