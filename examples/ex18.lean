/- Structuring proofs (cont.) -/

example : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro h
  have hp : p := h.left
  have hqr : q ∨ r := h.right

  show (p ∧ q) ∨ (p ∧ r)

  obtain hq | hr := hqr
  · left
    exact ⟨hp, hq⟩
  · right
    exact ⟨hp, hr⟩

example : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro h
  obtain ⟨hp, hqr⟩ := h

  obtain hq | hr := hqr
  · left
    exact ⟨hp, hq⟩
  · right
    exact ⟨hp, hr⟩

example : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  rintro ⟨hp, hqr⟩

  obtain hq | hr := hqr
  · left
    exact ⟨hp, hq⟩
  · right
    exact ⟨hp, hr⟩
