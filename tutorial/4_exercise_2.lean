/- Exercise 4.2: recursive functions -/

/- Worked example -/

def fib (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 1
  | n+2 => fib (n+1) + fib n

example : fib 5 = 8 := rfl

/- Exercises: fill in each definition, then replace `by sorry` with `rfl` -/

-- factorial 5 = 5 * 4 * 3 * 2 * 1
def factorial (n : Nat) : Nat :=
  match n with
  | 0 => sorry
  | n+1 => sorry

example : factorial 5 = 120 := by sorry

-- sumTo 4 = 4 + 3 + 2 + 1 + 0
def sumTo (n : Nat) : Nat :=
  sorry

example : sumTo 10 = 55 := by sorry

-- The number of elements in a list.
def len {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => sorry
  | _ :: rest => sorry

example : len [7, 8, 9] = 3 := by sorry
