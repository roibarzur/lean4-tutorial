/- AI 2: you write the statement, the agent writes the proof -/

/- The definitions from the demo -/

structure Stats where
  count : Nat
  total : Nat
deriving Repr

def Stats.ofSample (x : Nat) : Stats :=
  { count := 1, total := x }

def Stats.join (a b : Stats) : Stats :=
  { count := a.count + b.count, total := a.total + b.total }

class Mergeable (α : Type) where
  neutral : α
  merge : α → α → α
  merge_assoc : ∀ a b c : α, merge (merge a b) c = merge a (merge b c)
  neutral_merge : ∀ a : α, merge neutral a = a
  merge_neutral : ∀ a : α, merge a neutral = a

open Mergeable

instance : Mergeable Nat where
  neutral := 0
  merge a b := a + b
  merge_assoc := Nat.add_assoc
  neutral_merge := Nat.zero_add
  merge_neutral := Nat.add_zero

instance {α : Type} : Mergeable (List α) where
  neutral := []
  merge xs ys := xs ++ ys
  merge_assoc := List.append_assoc
  neutral_merge := List.nil_append
  merge_neutral := List.append_nil

instance : Mergeable Stats where
  neutral := { count := 0, total := 0 }
  merge := Stats.join
  merge_assoc := by
    intro a b c
    simp [Stats.join, Nat.add_assoc]
  neutral_merge := by
    intro a
    simp [Stats.join]
  merge_neutral := by
    intro a
    simp [Stats.join]

def reduce {α : Type} [Mergeable α] : List α → α
  | [] => neutral
  | x :: xs => merge x (reduce xs)

/- Functions on lists that you will need -/

#eval [4, 6, 11].map Stats.ofSample
-- [{ count := 1, total := 4 }, { count := 1, total := 6 }, { count := 1, total := 11 }]
#eval [4, 6, 11].length
-- 3
#eval [4, 6, 11].sum
-- 21
#eval [4, 6, 11].reverse
-- [11, 6, 4]

/-
The task

1. Write this claim below as a Lean theorem, with `by sorry` as its proof:

     For every list `xs` of numbers, reducing `xs.map Stats.ofSample` gives the summary
     whose count is the length of `xs` and whose total is the sum of `xs`.

   Your agent may explain an error message to you, but the statement must be your own.

2. Run `git add tutorial/6_ai.lean`. From now on, `git diff` shows only what changes after this point.

3. Give your agent this prompt, with the name of your theorem filled in:

     Prove `<your theorem>` in tutorial/6_ai.lean. Do not change the statement,
     do not use `sorry`, and do not add axioms. Compile the file with
     `lake env lean tutorial/6_ai.lean` after every change, and continue until
     it compiles with no errors and no warnings.

4. Add `#print axioms <your theorem>` after the proof. It must not list `sorryAx`.
5. Run `git diff tutorial/6_ai.lean`. The statement must be unchanged.

Extra: do the same with this claim.

     For every mergeable type, reducing a reversed list gives the same result as reducing the list.
-/
