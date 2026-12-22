/- AI 1: you give the statement, the agent writes the proof -/

module

public import Mathlib

open Finset

/-
The task

1. Give your agent this prompt:

     Prove `sum_first_odds` in tutorial/5_ai.lean. Do not change the statement,
     do not use `sorry`, and do not add axioms. Compile the file with
     `lake env lean tutorial/5_ai.lean` after every change, and continue until
     it compiles with no errors and no warnings.

2. Watch how it works: it edits the file, compiles it, reads the errors, and edits again.
3. Look at the output of `#print axioms` at the end of this file. It must not list `sorryAx`.
4. Run `git diff tutorial/5_ai.lean`. The statement must be unchanged.
5. Read the proof. What does each tactic do?
-/

-- The sum of the first n odd numbers is n²: 1 + 3 + 5 + ... + (2n - 1) = n²
public theorem sum_first_odds (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  sorry

#print axioms sum_first_odds
