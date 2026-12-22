/- Exercise 4.3: theorems that hold for every instance -/

/- From the demo -/

-- The interface: two operations, and three laws they must obey
class Mergeable (α : Type) where
  neutral : α
  merge : α → α → α
  merge_assoc : ∀ a b c : α, merge (merge a b) c = merge a (merge b c)
  neutral_merge : ∀ a : α, merge neutral a = a
  merge_neutral : ∀ a : α, merge a neutral = a

open Mergeable

-- `[Mergeable α]` reads: "for any type α that has a Mergeable instance"
def reduce {α : Type} [Mergeable α] : List α → α
  | [] => neutral
  | x :: xs => merge x (reduce xs)

theorem reduce_append {α : Type} [Mergeable α] (xs ys : List α) :
    reduce (xs ++ ys) = merge (reduce xs) (reduce ys) := by
  induction xs with
  | nil =>
    -- `simp [...]` unfolds `reduce` and rewrites with the law `neutral_merge`
    simp [reduce, neutral_merge]
  | cons x xs ih =>
    -- The list may also contain hypotheses (ih) and other laws
    simp [reduce, ih, merge_assoc]

/- Exercises: replace each `sorry` with a proof -/

example {α : Type} [Mergeable α] (a : α) : reduce [a] = a := by
  sorry

example {α : Type} [Mergeable α] (xs : List α) (a : α) :
    reduce (xs ++ [a]) = merge (reduce xs) a := by
  sorry
