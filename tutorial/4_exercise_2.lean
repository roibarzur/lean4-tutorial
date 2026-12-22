/- Exercise 4.2: an instance of a class -/

/- From the demo -/

class Mergeable (α : Type) where
  neutral : α
  merge : α → α → α
  merge_assoc : ∀ a b c : α, merge (merge a b) c = merge a (merge b c)
  neutral_merge : ∀ a : α, merge neutral a = a
  merge_neutral : ∀ a : α, merge a neutral = a

open Mergeable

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

/- Exercise: replace each `sorry` -/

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
