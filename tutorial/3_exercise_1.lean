/- Exercise 3.1: the simplifier `simp` -/

/- Worked examples -/

example (x y z : Nat) : (x + 0) * (0 + y * 1 + z * 0) = x * y := by
  simp

-- `simp at h` simplifies a hypothesis instead of the goal.
example (p : Nat → Prop) (x y z : Nat) (h : p ((x + 0) * (0 + y * 1 + z * 0))) :
    p (x * y) := by
  simp at h
  exact h

def f (m n : Nat) : Nat :=
  m + n + m

-- `simp [f]` also unfolds the definition `f`, and `simp [h]` also rewrites with `h`.
example (m n : Nat) (h : n = 1) (h' : 0 = m) : f m n = n := by
  simp [h, ← h', f]

def mk_symm (xs : List Nat) : List Nat :=
  xs ++ xs.reverse

-- `simp` already knows many library facts, here about `reverse` and `++`.
theorem reverse_mk_symm (xs : List Nat) : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

/- Exercises: replace each `sorry` with a proof -/

example (xs : List Nat) : (xs ++ []).length + 0 = xs.length := by
  sorry

example (p : Nat → Prop) (x : Nat) (h : p (x * 1 + 0)) : p x := by
  sorry

def double (n : Nat) : Nat :=
  n + n

example (n : Nat) (h : n = 2) : double n = 4 := by
  sorry

example (xs ys : List Nat) : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  sorry
