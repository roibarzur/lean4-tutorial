/- Exercise 4.2: recursive functions, and functions as arguments -/

/- Worked examples -/

def fib (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 1
  | n+2 => fib (n+1) + fib n

example : fib 5 = 8 := rfl

-- A function can take another function as an argument.
def twice (f : Nat → Nat) (a : Nat) :=
  f (f a)

-- `(· + 2)` is syntax sugar for `(fun x => x + 2)`.
example : twice (· + 2) 10 = 14 := rfl

/- Exercises: fill in each definition, then replace `by sorry` with `rfl` -/

-- factorial 5 = 5 * 4 * 3 * 2 * 1
def factorial (n : Nat) : Nat :=
  match n with
  | 0 => sorry
  | n+1 => sorry

example : factorial 5 = 120 := by sorry

-- The number of elements in a list.
def len {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => sorry
  | _ :: rest => sorry

example : len [7, 8, 9] = 3 := by sorry

-- Apply `f` to `a`, `n` times.
def applyN (f : Nat → Nat) (n : Nat) (a : Nat) : Nat :=
  match n with
  | 0 => sorry
  | n+1 => sorry

example : applyN (· + 2) 3 10 = 16 := by sorry
