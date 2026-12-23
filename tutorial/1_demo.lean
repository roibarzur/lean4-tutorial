/- Part 1: a demo, followed by exercises 1.1 to 1.4 -/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/- ============================================================================
   Demo: sums of even numbers are even
   ============================================================================ -/

-- `Even` is defined in the library: `Even a` means `∃ r, a = r + r`
#check Even

-- For concrete numbers Lean can compute whether they are even
#eval Even 2
-- true
#eval Even 3
-- false

-- Lets us write `sum_empty` instead of `Finset.sum_empty`
open Finset

-- The sum of two even numbers is even
lemma even_of_even_add_even
  {n m : ℕ}
  (hn : Even n)
  (hm : Even m)
  : Even (n + m)
  := by
    -- Replace `Even` by its definition, in the goal and in the hypotheses
    unfold Even at *

    -- n is even, so n = rn + rn for some rn
    obtain ⟨rn, hrn⟩ := hn

    -- m is even, so m = rm + rm for some rm
    obtain ⟨rm, hrm⟩ := hm

    -- We need some r with n + m = r + r: take r = rn + rm
    use rn + rm

    -- Substitute n and m
    rw [hrn, hrm]

    -- Both sides are equal by the rules of arithmetic
    ring

-- 2 is even, because 2 = 1 + 1
lemma even_two' : Even 2 := by
  -- Replace `Even` by its definition
  unfold Even

  -- Take r = 1 (Lean checks 2 = 1 + 1 by itself)
  use 1

-- 4 = 2 + 2 is even: give the first lemma two proofs that 2 is even
example : Even 4 := even_of_even_add_even even_two' even_two'

-- The sum of finitely many even numbers is even:
--   I is a finite set of indices, nums i is the number at index i,
--   and hnums says that each of these numbers is even
theorem even_of_sum_even
  {ι : Type*}
  (I : Finset ι)
  (nums : ι → ℕ)
  (hnums : ∀ i ∈ I, Even (nums i))
  : Even (∑ i ∈ I, nums i)
  := by
    -- Allow testing whether two indices are equal (finite sets need this)
    classical

    -- Induction on the finite set I: it is either empty,
    -- or a smaller set with one new element inserted
    induction I using Finset.induction_on

    -- Base case: I is empty
    case empty =>
      -- The empty sum is 0
      rw [sum_empty]

      -- 0 is even
      norm_num

    -- Inductive step: the set is I with a new index n inserted.
    --   n_not_in_I : n is not in I
    --   even_sum_I : the induction hypothesis,
    --                if all numbers in I are even then their sum is even
    case insert n I n_not_in_I even_sum_I =>
      -- Split off the new element: the sum is nums n + (the sum over I).
      -- This is only true when n is not in I, which is added as a last goal
      rw [Finset.sum_insert]

      -- A sum of two even numbers is even, so show that each part is even
      apply even_of_even_add_even

      · -- nums n is even by hnums, if n is in the set
        apply hnums

        -- n is in the set, since it was just inserted
        exact mem_insert_self n I

      · -- The sum over I is even by the induction hypothesis,
        -- if all numbers in I are even
        apply even_sum_I

        -- Take an index i in I
        intro i iI

        -- nums i is even by hnums, if i is in the set
        apply hnums

        -- i is in the set, since it is in I
        exact mem_insert_of_mem iI

      · -- The last goal, from splitting the sum: n is not in I
        exact n_not_in_I

-- 8 is even, because it is a sum of four 2s
example : Even 8 := by
  -- Write 8 as the sum of 2 over the four indices 0, 1, 2, 3 (checked by computation)
  have eight_eq : 8 = ∑ i : Fin 4, 2 := by rfl

  -- Replace 8 by this sum
  rw [eight_eq]

  -- Use the theorem: it remains to show that each number in the sum is even
  apply even_of_sum_even

  -- Take an index i (the proof that it is in the set is not needed)
  intro i _

  -- Check each of the four values of i: the number is always 2, which is even
  fin_cases i <;> exact even_two'



/- ============================================================================
   Exercise 1.1: rewriting with `rw`, finishing with `ring`
   ============================================================================ -/

/- Reminder from the demo -/

example (n m rn rm : ℕ) (hrn : n = rn + rn) (hrm : m = rm + rm) :
    n + m = rn + rm + (rn + rm) := by
  -- `rw [h]` uses an equation `h : a = b` to replace `a` by `b` in the goal.
  -- Here it replaces n by rn + rn, and then m by rm + rm
  rw [hrn, hrm]

  -- `ring` proves an equality that follows from the rules of arithmetic
  ring


/- Exercises: replace each `sorry` with a proof -/

example (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a = c := by
  sorry

example (n k : ℕ) (h : n = 2 * k) : n + n = 4 * k := by
  sorry



/- ============================================================================
   Exercise 1.2: proving "there exists" with `use`
   ============================================================================ -/

/- Reminder from the demo -/

example : Even 2 := by
  -- `unfold` replaces a name by its definition: the goal becomes ∃ r, 2 = r + r
  unfold Even

  -- `use` proves a "there exists" goal by giving the value: here r = 1
  use 1


/- Exercises: replace each `sorry` with a proof -/

example : Even 6 := by
  sorry

example : ∃ (r : ℕ), r + 3 = 5 := by
  sorry



/- ============================================================================
   Exercise 1.3: using "there exists" with `obtain`
   ============================================================================ -/

/- Reminder from the demo -/

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m) := by
  -- `at *` unfolds in the hypotheses as well: hn becomes ∃ r, n = r + r
  unfold Even at *

  -- `obtain` unpacks a "there exists" hypothesis:
  -- rn is the value, and hrn : n = rn + rn is what we know about it
  obtain ⟨rn, hrn⟩ := hn
  obtain ⟨rm, hrm⟩ := hm

  -- The value we give may be built from the ones we unpacked
  use rn + rm

  -- Substitute n and m, then finish by arithmetic
  rw [hrn, hrm]
  ring


/- Exercises: replace each `sorry` with a proof -/

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  sorry

example {n : ℕ} (h : ∃ (k : ℕ), n = 2 * k) : Even n := by
  sorry



/- ============================================================================
   Exercise 1.4: using lemmas that are already proved
   ============================================================================ -/

/- Reminder from the demo -/

-- A lemma works like a function: given proofs of its hypotheses, it returns a proof
-- of its conclusion. `exact` closes the goal with such a proof.
-- Here n = 2 and m = 2, and Lean accepts 2 + 2 as 4
example : Even 4 := by
  exact even_of_even_add_even even_two' even_two'

example {n : ℕ} (hn : Even n) : Even (n + 2) := by
  -- `apply` works backwards: the goal matches the conclusion of the lemma,
  -- so it is replaced by the lemma's hypotheses, one goal for each
  apply even_of_even_add_even

  -- First goal: Even n
  · exact hn

  -- Second goal: Even 2
  · exact even_two'


/- Exercises: prove each statement using `even_of_even_add_even` and `even_two'` from the demo,
   without unfolding `Even` -/

example : Even 6 := by
  sorry

example {n m : ℕ} (hn : Even n) (hm : Even m) : Even (n + m + 2) := by
  sorry
