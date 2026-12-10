/- More tactics -/

example : p ∧ q → q ∧ p := by
  intro h
  cases h
  constructor <;> assumption

example : p ∧ ¬ p → q := by
  rintro ⟨hp, hnp⟩
  contradiction
