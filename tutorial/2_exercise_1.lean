/- Exercise 2.1: "implies" and "and" with `intro`, `constructor`, `exact`, `apply` -/

/- Worked examples -/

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

/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) : p → q → p := by
  sorry

example (p q : Prop) : p → q → q ∧ p := by
  sorry

example (p q r : Prop) : (p → q) → (q → r) → p → r := by
  sorry

example (p q r : Prop) : p → q → r → (p ∧ q) ∧ r := by
  sorry
