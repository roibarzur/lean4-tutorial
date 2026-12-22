/- Exercise 3.2: divisibility, and reusing a lemma -/

module

import Mathlib

/- From the demo -/

-- If a prime divides a square, it divides the number itself
lemma dvd_of_dvd_square {p : ℕ} (hp : Nat.Prime p) {n : ℕ} (hpn2 : p ∣ n ^ 2) : p ∣ n := by
  rw [pow_two] at hpn2
  have gcd_dvd_p := Nat.gcd_dvd_left p n
  rcases Nat.Prime.eq_one_or_self_of_dvd hp _ gcd_dvd_p with (hg | hg)
  · rw [← one_mul n, ← hg, ← Nat.gcd_mul_right]
    apply Nat.dvd_gcd
    · apply dvd_mul_right
    · exact hpn2
  · rw [← hg]
    apply Nat.gcd_dvd_right

example (p m' n' : ℕ) (hp : Nat.Prime p) (h_reduced : m' ^ 2 = p * n' ^ 2) : p ∣ m' := by
  -- `p ∣ a` means "a = p * c for some c". To prove it, give c and the equation
  -- inside `⟨ ⟩`: here c = n' ^ 2, and h_reduced is the equation
  have hpm2 : p ∣ m' ^ 2 := ⟨n' ^ 2, h_reduced⟩

  -- Use the lemma above: give it the two facts it needs
  have hpm : p ∣ m' := dvd_of_dvd_square hp hpm2

  exact hpm

/- Exercises: replace each `sorry` with a proof -/

example (p m k : ℕ) (h : m = p * k) : p ∣ m := by
  sorry

example (p n k : ℕ) (hp : Nat.Prime p) (h : n ^ 2 = p * k) : p ∣ n := by
  sorry
