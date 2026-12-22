/- Structures and type classes: one `reduce` for many types -/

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
