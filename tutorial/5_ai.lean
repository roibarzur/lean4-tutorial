/- AI 1: you give the statement, the agent writes the proof -/

module

public import Mathlib

open Finset

/-
The task

Your agent needs the lean-lsp MCP server: https://github.com/oOo0oOo/lean-lsp-mcp

1. Give your agent this prompt:

     Prove `sum_first_odds` in tutorial/5_ai.lean. Do not change the statement,
     do not use `sorry`, and do not add axioms. Check your work with the lean-lsp
     tools instead of compiling the file, and continue until the file has no
     errors and no warnings.

2. Watch how it works: it edits the file, asks Lean for the errors and the goal, and edits again.
3. Look at the output of `#print axioms` at the end of this file. It must not list `sorryAx`.
4. Check that the statement is unchanged, for example with `git diff`.
5. Read the proof. What does each tactic do?
-/

-- The sum of the first n odd numbers is n²: 1 + 3 + 5 + ... + (2n - 1) = n²
public theorem sum_first_odds (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  sorry

#print axioms sum_first_odds
