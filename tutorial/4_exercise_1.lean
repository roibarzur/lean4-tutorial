/- Exercise 4.1: structures and functions -/

/- From the demo -/

-- A structure bundles several values. Each field has a name and a type
structure Stats where
  count : Nat
  total : Nat
deriving Repr

-- A new value is written with `{ field := value, ... }`,
-- and a field of `a` is read with `a.count`
def Stats.join (a b : Stats) : Stats :=
  { count := a.count + b.count, total := a.total + b.total }

-- A function on lists is defined by two cases, like `reduce` in the demo:
-- the empty list, and a first element `x` followed by the rest `xs`
def sumAll : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumAll xs

-- `simp [sumAll]` unfolds the definition and simplifies what is left
example : sumAll [1, 2, 3] = 6 := by
  simp [sumAll]

/- Exercises: fill in each definition, then replace `by sorry` with a proof -/

-- Add one more sample `x` to a summary.
def Stats.addSample (s : Stats) (x : Nat) : Stats :=
  sorry

example : (Stats.addSample { count := 2, total := 10 } 5).total = 15 := by sorry

-- The number of elements in a list.
def len : List Nat → Nat
  | [] => sorry
  | _ :: xs => sorry

example : len [7, 8, 9] = 3 := by sorry
