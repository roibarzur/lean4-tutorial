/- "Hello world" -/

#eval "hello" ++ " " ++ "world"
-- "hello world"

#check true
-- Bool

def x := 10

#eval x + 2
-- 12

def double2 (x : Int) := 2*x

#eval double2 3
-- 6
#check double2
-- Int → Int
theorem double2_eq : double2 4 = 8 := rfl

#print axioms double2_eq
