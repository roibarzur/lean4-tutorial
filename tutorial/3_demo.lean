/- Part 3: a demo, followed by exercises 3.1 to 3.5 -/

module

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/- ============================================================================
   Demo: the square root of a prime is irrational
   ============================================================================ -/

#check Nat.Prime 3

example : Irrational √2 := by exact irrational_sqrt_two

lemma dvd_of_dvd_square
  {p : ℕ} (hp : Nat.Prime p)
  {n : ℕ} (hpn2 : p ∣ n ^ 2)
  : p ∣ n
  := by
    -- n^2 = n * n
    rw [pow_two] at hpn2

    -- gcd p n divides the prime p
    have gcd_dvd_p := Nat.gcd_dvd_left p n

    -- The gcd is either 1 or p
    rcases Nat.Prime.eq_one_or_self_of_dvd
       hp _         gcd_dvd_p with (hg | hg)
    -- hp (p.gcd n) gcd_dvd_p with (hg | hg)

    · -- gcd p n = 1: then n = p.gcd n * n = (p * n).gcd (n * n)
      --              and p divides both sides
      rw [← one_mul n, ← hg, ← Nat.gcd_mul_right]
      apply Nat.dvd_gcd
      · apply dvd_mul_right
      · exact hpn2
    · -- gcd p n = p: then p = gcd p n ∣ n
      rw [← hg]
      apply Nat.gcd_dvd_right

theorem sqrt_prime_irrational_nat
  {p : ℕ} (hp : Nat.Prime p)
  : ¬ ∃ (m : ℕ) (n : ℕ),
    n > 0
    ∧ p * n^2 = m^2
  := by
    -- Introduce the contrapositive as a hypothesis
    rintro ⟨m, n, npos, h⟩

    -- Write m/n in lowest terms: m = m' * g, n = n' * g with m', n' coprime
    obtain ⟨m', n', hcop, hm', hn'⟩ := Nat.exists_coprime m n

    -- Set shorthand for gcd
    set g := m.gcd n

    -- Note that it is positive
    have hg : g > 0 := Nat.gcd_pos_of_pos_right m npos

    -- Cancel g^2 to get m'^2 = p * n'^2
    have h_reduced : m' ^ 2 = p * n' ^ 2 := by
      symm
      rw [hn', hm'] at h
      rw [Nat.mul_pow, Nat.mul_pow] at h
      rw [← mul_assoc] at h
      apply Nat.eq_of_mul_eq_mul_right (by positivity) at h
      exact h

    -- p divides m'^2 and m'
    have hpm2 : p ∣ m' ^ 2 := ⟨n' ^ 2, h_reduced⟩
    have hpm : p ∣ m' := dvd_of_dvd_square hp hpm2

    -- Write m' = p * k
    have ⟨k, hk⟩ := hpm

    -- Cancel p to get n'^2 = p * k^2
    have h_reduced_2 : n' ^ 2 = p * k ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← h_reduced, hk]
      ring

    -- So p divides n'^2 and n' as well
    have hpn2 : p ∣ n' ^ 2 := ⟨k ^ 2, h_reduced_2⟩
    have hpn : p ∣ n' := dvd_of_dvd_square hp hpn2

    -- m' and n' are coprime
    have not_m'_coprime_n' : ¬ m'.Coprime n' := by
      rw [Nat.Prime.not_coprime_iff_dvd]
      use p

    contradiction

theorem sqrt_prime_irrational_div
  {p : ℕ} (hp : Nat.Prime p)
  : ¬ ∃ (m : ℕ) (n : ℕ),
    n > 0
    ∧ (↑(m) : ℝ) / ↑(n) = √p
  := by
    -- Use the previous theorem
    have h := sqrt_prime_irrational_nat hp

    -- Flip the implication direction
    contrapose h

    -- Introduce the contrapositive as a hypothesis
    obtain ⟨m, n, npos, h⟩ := h

    -- Provide the required values
    use m, n, npos

    -- Flip sides
    symm at h

    -- Show both sides are nonnegative
    have lhs_nonneg : (↑p : ℝ) ≥ 0 := by positivity
    have rhs_nonneg : (↑m : ℝ) / ↑n ≥ 0 := by positivity

    -- Square
    rw [Real.sqrt_eq_iff_eq_sq lhs_nonneg rhs_nonneg] at h

    -- Multiply by the denominator
    field_simp at h

    -- Move the equation from ℝ to ℕ
    exact_mod_cast h

theorem sqrt_prime_irrational
  {p : ℕ} (hp : Nat.Prime p)
  : Irrational √p
  := by
    -- Use the previous theorem
    have h := sqrt_prime_irrational_div hp

    -- Flip the implication direction
    contrapose h

    -- Apply the definition of irrationality (this is not how it is formally defined but it's equivalent)
    rw [irrational_iff_ne_rational] at h

    -- Tidy up
    push Not at h

    -- Instantiate the existential quantifiers
    obtain ⟨a, b, b_ne_zero, h⟩ := h

    -- Note that the square root of a prime is positive
    have : √↑p > 0 := by
      have : p ≥ 2 := Nat.Prime.two_le hp
      positivity

    -- Split to cases to handle negative values
    match a, b with
    | Int.ofNat m, Int.ofNat n =>
      -- Construct example
      use m, n
      constructor
      · simp at b_ne_zero
        positivity
      · simp at h
        symm
        exact h

    | Int.negSucc m, Int.ofNat n =>
      -- Impossible because a negative divided by a positive is negative
      simp at h
      have : (-(1 : ℝ) + -↑m) / ↑n ≤ 0 := by
        rw [← neg_add_rev, neg_div, neg_nonpos]
        positivity

      have : 0 < 0 := by linarith

      contradiction

    | Int.ofNat m, Int.negSucc n =>
      -- Impossible because a positive divided by a negative is negative
      simp at h
      have : (↑m : ℝ) / (-1 + -↑n) ≤ 0 := by
        rw [← neg_add_rev, div_neg, neg_nonpos]
        positivity

      have : 0 < 0 := by linarith

      contradiction

    | Int.negSucc m, Int.negSucc n =>
      -- Construct example
      use m + 1, n + 1
      simp at h
      constructor
      · positivity
      · rw [← neg_div_neg_eq] at h
        simp at h
        symm
        simpa



/- ============================================================================
   Exercise 3.1: rewriting in a hypothesis with `rw ... at`
   ============================================================================ -/

/- Reminder from the demo -/

example (p n : ℕ) (hpn2 : p ∣ n ^ 2) (h : p ∣ n * n → p ∣ n) : p ∣ n := by
  -- `at` rewrites in a hypothesis instead of the goal.
  -- `pow_two` is the library fact n ^ 2 = n * n, so hpn2 becomes p ∣ n * n
  rw [pow_two] at hpn2

  apply h
  exact hpn2


/- Exercises: replace each `sorry` with a proof -/

example (p n : ℕ) (hpn2 : p ∣ n ^ 2) : p ∣ n * n := by
  sorry

example (a b : ℕ) (h : a = b) (h2 : a ∣ 12) : b ∣ 12 := by
  sorry



/- ============================================================================
   Exercise 3.2: rewriting from right to left with `←`
   ============================================================================ -/

/- Reminder from the demo -/

example (p n g : ℕ) (hg : g = p) (h : g ∣ n) : p ∣ n := by
  -- `←` uses the equation from right to left: it replaces p by g in the goal
  rw [← hg]

  exact h


/- Exercises: replace each `sorry` with a proof -/

example (f : ℕ → ℕ) (a b : ℕ) (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
  sorry

example (p n : ℕ) (h : p ∣ n * n) : p ∣ n ^ 2 := by
  sorry



/- ============================================================================
   Exercise 3.3: divisibility, and reusing a lemma
   ============================================================================ -/

/- Reminder from the demo -/

-- `dvd_of_dvd_square` from the demo: if a prime divides a square,
-- it divides the number itself
example (p m' n' : ℕ) (hp : Nat.Prime p) (h_reduced : m' ^ 2 = p * n' ^ 2) : p ∣ m' := by
  -- `p ∣ a` means "a = p * c for some c". To prove it, give c and the equation
  -- inside `⟨ ⟩`: here c = n' ^ 2, and h_reduced is the equation
  have hpm2 : p ∣ m' ^ 2 := ⟨n' ^ 2, h_reduced⟩

  -- Use the lemma: give it the two facts it needs
  have hpm : p ∣ m' := dvd_of_dvd_square hp hpm2

  exact hpm


/- Exercises: replace each `sorry` with a proof -/

example (p m k : ℕ) (h : m = p * k) : p ∣ m := by
  sorry

example (p n k : ℕ) (hp : Nat.Prime p) (h : n ^ 2 = p * k) : p ∣ n := by
  sorry



/- ============================================================================
   Exercise 3.4: `positivity`
   ============================================================================ -/

/- Reminder from the demo -/

-- `positivity` proves that an expression is positive or nonnegative.
-- `(↑m : ℝ)` is the natural number m seen as a real number
example (m n : ℕ) : (↑m : ℝ) / ↑n ≥ 0 := by
  positivity


/- Exercises: replace each `sorry` with a proof -/

example (p : ℕ) : (↑p : ℝ) ≥ 0 := by
  sorry

example (m n : ℕ) : (↑m : ℝ) ^ 2 + ↑n + 1 > 0 := by
  sorry



/- ============================================================================
   Exercise 3.5: splitting an "or" into cases with `rcases`
   ============================================================================ -/

/- Reminder from the demo -/

example (p n g : ℕ) (h1 : 1 ∣ n) (hp : p ∣ n) (h : g = 1 ∨ g = p) : g ∣ n := by
  -- `rcases` splits an "or" hypothesis into two cases, one goal for each.
  -- In both cases the fact we get is called hg
  rcases h with (hg | hg)

  -- First case: hg : g = 1
  · rw [hg]
    exact h1

  -- Second case: hg : g = p
  · rw [hg]
    exact hp


/- Exercises: replace each `sorry` with a proof -/

example (p q g : ℕ) (hp : p > 0) (hq : q > 0) (h : g = p ∨ g = q) : g > 0 := by
  sorry

example (a b : ℕ) (h : a = b ∨ b = a) : a = b := by
  sorry
