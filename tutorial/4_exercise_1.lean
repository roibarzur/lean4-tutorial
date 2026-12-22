/- Exercise 4.1: defining a function by cases, and proving by cases -/

/- Worked example -/

inductive Weekday where
  | sunday | monday | tuesday | wednesday
  | thursday | friday | saturday

open Weekday

def Weekday.next : Weekday → Weekday
  | sunday    => monday
  | monday    => tuesday
  | tuesday   => wednesday
  | wednesday => thursday
  | thursday  => friday
  | friday    => saturday
  | saturday  => sunday

def Weekday.previous : Weekday → Weekday
  | sunday    => saturday
  | monday    => sunday
  | tuesday   => monday
  | wednesday => tuesday
  | thursday  => wednesday
  | friday    => thursday
  | saturday  => friday

theorem Weekday.next_previous (d : Weekday) : d.next.previous = d := by
  cases d <;> rfl -- one goal per day, each closed by `rfl`

/- Exercises: replace each `sorry` -/

theorem Weekday.previous_next (d : Weekday) : d.previous.next = d := by
  sorry

-- A week has seven days.
example (d : Weekday) : d.next.next.next.next.next.next.next = d := by
  sorry

inductive Light where
  | red | yellow | green

-- Define the usual cycle: red, then green, then yellow, then red again.
def Light.next (l : Light) : Light :=
  sorry

example (l : Light) : l.next.next.next = l := by
  sorry
