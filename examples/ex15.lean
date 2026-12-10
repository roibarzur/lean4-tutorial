/- intro tactic variants -/

example (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro (Exists.intro w (And.intro hp hq))
  exact Exists.intro w (And.intro hq hp)

example (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, ⟨hp, hq⟩⟩
  exact ⟨w, ⟨hq, hp⟩⟩

example (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, hp, hq⟩
  exact ⟨w, hq, hp⟩
