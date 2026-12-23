/- Part 4: a demo, followed by exercises 4.1 to 4.4 -/

/- ============================================================================
   Demo: Structures and type classes: one `reduce` for many types
   ============================================================================ -/

/- 1. A structure bundles several pieces of data into one type -/

-- A summary of a batch of measurements: how many there were, and their sum.
structure Stats where
  count : Nat
  total : Nat
deriving Repr

def Stats.ofSample (x : Nat) : Stats :=
  { count := 1, total := x }

-- Join the summaries of two batches.
def Stats.join (a b : Stats) : Stats :=
  { count := a.count + b.count, total := a.total + b.total }

#eval (Stats.ofSample 4).join (Stats.ofSample 6)
-- { count := 2, total := 10 }

/- 2. A class is an interface: operations, together with the laws they obey -/

-- A type whose values can be merged, with a neutral value that changes nothing.
class Mergeable (α : Type) where
  neutral : α
  merge : α → α → α
  merge_assoc : ∀ a b c : α, merge (merge a b) c = merge a (merge b c)
  neutral_merge : ∀ a : α, merge neutral a = a
  merge_neutral : ∀ a : α, merge a neutral = a

open Mergeable

/- 3. An instance implements the interface for one type, and proves its laws -/

-- Numbers are merged by adding. The laws are already in the library.
instance : Mergeable Nat where
  neutral := 0
  merge a b := a + b
  merge_assoc := Nat.add_assoc
  neutral_merge := Nat.zero_add
  merge_neutral := Nat.add_zero

-- Lists are merged by appending.
instance {α : Type} : Mergeable (List α) where
  neutral := []
  merge xs ys := xs ++ ys
  merge_assoc := List.append_assoc
  neutral_merge := List.nil_append
  merge_neutral := List.append_nil

-- For our own structure we prove the laws ourselves.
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

/- 4. Code written against the interface works for every instance -/

-- `[Mergeable α]` reads: "for any type `α` that has a `Mergeable` instance".
def reduce {α : Type} [Mergeable α] : List α → α
  | [] => neutral
  | x :: xs => merge x (reduce xs)

#eval reduce [1, 2, 3, 4]
-- 10
#eval reduce [[1, 2], [3], [4, 5]]
-- [1, 2, 3, 4, 5]
#eval reduce [Stats.ofSample 4, Stats.ofSample 6, Stats.ofSample 11]
-- { count := 3, total := 21 }

/- 5. A theorem proved from the laws holds for every instance -/

-- Splitting the input in two, reducing each part and merging the results
-- gives the same answer as reducing everything at once.
theorem reduce_append {α : Type} [Mergeable α] (xs ys : List α) :
    reduce (xs ++ ys) = merge (reduce xs) (reduce ys) := by
  induction xs with
  | nil =>
    simp [reduce, neutral_merge]
  | cons x xs ih =>
    simp [reduce, ih, merge_assoc]

#print axioms reduce_append

-- The same theorem, used for one particular instance.
example (day1 day2 : List Stats) :
    reduce (day1 ++ day2) = (reduce day1).join (reduce day2) :=
  reduce_append day1 day2



/- ============================================================================
   Exercise 4.1: structures
   ============================================================================ -/

/- Reminder from the demo -/

-- `Stats` from the demo bundles two values, `count` and `total`.
-- A new value is written with `{ field := value, ... }`,
-- and a field of `a` is read with `a.count`
def Stats.double (a : Stats) : Stats :=
  { count := a.count * 2, total := a.total * 2 }

-- `simp [Stats.double]` unfolds the definition and simplifies what is left
example : (Stats.double { count := 2, total := 10 }).total = 20 := by
  simp [Stats.double]


/- Exercises: fill in the definition, then replace `by sorry` with a proof -/

-- Add one more sample `x` to a summary.
def Stats.addSample (s : Stats) (x : Nat) : Stats :=
  sorry

example : (Stats.addSample { count := 2, total := 10 } 5).total = 15 := by sorry



/- ============================================================================
   Exercise 4.2: functions on lists
   ============================================================================ -/

/- Reminder from the demo -/

-- A function on lists is defined by two cases, like `reduce` in the demo:
-- the empty list, and a first element `x` followed by the rest `xs`
def sumAll : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumAll xs

-- `simp [sumAll]` unfolds the definition and simplifies what is left
example : sumAll [1, 2, 3] = 6 := by
  simp [sumAll]


/- Exercises: fill in the definition, then replace `by sorry` with a proof -/

-- The number of elements in a list.
def len : List Nat → Nat
  | [] => sorry
  | _ :: xs => sorry

example : len [7, 8, 9] = 3 := by sorry



/- ============================================================================
   Exercise 4.3: an instance of a class
   ============================================================================ -/

/- Reminder from the demo -/

-- An instance gives the two operations for one type and proves the three laws for it,
-- like `instance : Mergeable Stats` in the demo. This is the first law of that instance:
example : ∀ a b c : Stats, (a.join b).join c = a.join (b.join c) := by
  -- The law starts with "for all a b c": `intro` names them
  intro a b c

  -- Unfold `Stats.join`; what is left is the library fact
  -- `Nat.add_assoc : a + b + c = a + (b + c)`, once for each field
  simp [Stats.join, Nat.add_assoc]


/- Exercises: replace each `sorry` -/

-- Vectors in the plane are merged by adding them coordinate by coordinate.
structure Vec where
  x : Nat
  y : Nat

instance : Mergeable Vec where
  neutral := sorry
  merge a b := sorry
  merge_assoc := by sorry
  neutral_merge := by sorry
  merge_neutral := by sorry



/- ============================================================================
   Exercise 4.4: theorems that hold for every instance
   ============================================================================ -/

/- Reminder from the demo -/

-- `[Mergeable α]` reads: "for any type α that has a Mergeable instance".
-- This is the first case of `reduce_append` from the demo
example {α : Type} [Mergeable α] (ys : List α) :
    reduce ([] ++ ys) = merge (reduce []) (reduce ys) := by
  -- `simp [...]` unfolds `reduce` and rewrites with the law `neutral_merge`.
  -- The list may also contain other laws, and theorems such as `reduce_append`
  simp [reduce, neutral_merge]


/- Exercises: replace each `sorry` with a proof -/

example {α : Type} [Mergeable α] (a : α) : reduce [a] = a := by
  sorry

example {α : Type} [Mergeable α] (xs : List α) (a : α) :
    reduce (xs ++ [a]) = merge (reduce xs) a := by
  sorry
