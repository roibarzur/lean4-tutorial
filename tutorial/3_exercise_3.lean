/- Exercise 3.3 (stretch): "or" with `left`, `right` and case splits -/

/- Worked example -/

example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro h
  obtain ⟨hp, hqr⟩ := h
  -- split into the two cases of `q ∨ r`
  obtain hq | hr := hqr
  · left
    constructor
    · exact hp
    · exact hq
  · right
    constructor
    · exact hp
    · exact hr

/- Exercises: replace each `sorry` with a proof -/

example (p q : Prop) : p → p ∨ q := by
  sorry

example (p q : Prop) : p ∨ q → q ∨ p := by
  sorry

example (p q r : Prop) : p ∨ q → (p → r) → (q → r) → r := by
  sorry
