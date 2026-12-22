/- Exercise 4.4 (stretch): instances of a class -/

/- The class from the demo -/

class Mergeable (α : Type) where
  neutral : α
  merge : α → α → α
  merge_assoc : ∀ a b c : α, merge (merge a b) c = merge a (merge b c)
  neutral_merge : ∀ a : α, merge neutral a = a
  merge_neutral : ∀ a : α, merge a neutral = a

/- Worked examples (from the demo) -/

instance : Mergeable Nat where
  neutral := 0
  merge a b := a + b
  merge_assoc := Nat.add_assoc
  neutral_merge := Nat.zero_add
  merge_neutral := Nat.add_zero

structure Stats where
  count : Nat
  total : Nat

def Stats.join (a b : Stats) : Stats :=
  { count := a.count + b.count, total := a.total + b.total }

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

/- Exercises: replace each `sorry` -/

-- Booleans are merged with "or", written `a || b`. What is the neutral value?
-- Hint for the laws: `intro` the variables, then `cases` on each one.
instance : Mergeable Bool where
  neutral := sorry
  merge a b := sorry
  merge_assoc := by sorry
  neutral_merge := by sorry
  merge_neutral := by sorry

-- Vectors in the plane are merged by adding them coordinate by coordinate.
-- Hint for the laws: follow the `Stats` instance above; `Int.add_assoc` is in the library.
structure Vec where
  x : Int
  y : Int

instance : Mergeable Vec where
  neutral := sorry
  merge a b := sorry
  merge_assoc := by sorry
  neutral_merge := by sorry
  merge_neutral := by sorry
