/- Exercise 4.3: structures -/

/- Worked example -/

structure Point where
  x : Int := 0
  y : Int := 0

#eval { x := 10, y := 20 : Point }

def p : Point := { y := 20 }

#eval p.x
-- 0
#eval { p with x := 5 }
-- { x := 5, y := 20 }

def Point.double (q : Point) : Point :=
  { x := 2 * q.x, y := 2 * q.y }

example : (Point.double { x := 1, y := 2 }).y = 4 := rfl

/- Exercises: fill in each definition, then replace `by sorry` with `rfl` -/

-- Add two points coordinate by coordinate.
def Point.add (a b : Point) : Point :=
  sorry

example : (Point.add { x := 1, y := 2 } { x := 10, y := 20 }).x = 11 := by sorry

-- Exchange the two coordinates.
def Point.swap (q : Point) : Point :=
  sorry

example (q : Point) : q.swap.swap = q := by sorry

structure Rectangle where
  width : Nat
  height : Nat

def Rectangle.area (r : Rectangle) : Nat :=
  sorry

example : Rectangle.area { width := 3, height := 4 } = 12 := by sorry
