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

-- Booleans are merged with "and". For a small type, the laws are proved by checking every case.
instance : Mergeable Bool where
  neutral := true
  merge a b := a && b
  merge_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  neutral_merge := by
    intro a
    cases a <;> rfl
  merge_neutral := by
    intro a
    cases a <;> rfl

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

-- Two alarms are merged into one that rings when either of them rings.
inductive Alarm where
  | quiet | ringing

instance : Mergeable Alarm where
  neutral := sorry
  merge a b := sorry
  merge_assoc := by sorry
  neutral_merge := by sorry
  merge_neutral := by sorry
