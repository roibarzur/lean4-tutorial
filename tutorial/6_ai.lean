/- AI 2: build a verified adder with your agent -/

-- From here on you write the prompts yourself.

/- Bits and numbers -/

-- A bit as a number.
def bit (b : Bool) : Nat :=
  if b then 1 else 0

-- A list of bits as a number, lowest bit first.
def value : List Bool → Nat
  | [] => 0
  | b :: bs => bit b + 2 * value bs

#eval value [true, false, true]
-- 5

/- Boolean operators and pairs -/

#eval true && false
-- false ("and")
#eval true || false
-- true ("or")
#eval !true
-- false ("not")
#eval xor true false
-- true ("exclusive or": exactly one of the two is true)

-- A pair is written `(x, y)` and its type is written with `×`.
-- Its two parts are `.1` and `.2`
#eval (true, false).1
-- true

/- Worked example: a half adder -/

-- Adds two bits. Returns the sum bit and the carry bit.
def halfAdder (a b : Bool) : Bool × Bool :=
  (xor a b, a && b)

#eval halfAdder true true
-- (false, true)

-- The sum bit plus twice the carry bit is the number of inputs that are `true`.
theorem halfAdder_correct (a b : Bool) :
    bit (halfAdder a b).1 + 2 * bit (halfAdder a b).2 = bit a + bit b := by
  -- `cases a` splits the goal in two: one where `a` is `false`, one where it is `true`.
  -- `<;>` applies the next tactic to every goal, so we get all four combinations.
  -- In each one both sides compute to the same number, which `rfl` checks
  cases a <;> cases b <;> rfl



/- ============================================================================
   Part 1: a full adder
   ============================================================================ -/

/-
1. By hand, write `fullAdder`.
2. Have your agent prove `fullAdder_correct`, or show you inputs for which it fails.
3. If your adder was wrong, correct it by hand and ask again.
-/

-- Adds three bits: one bit from each number, and the carry from the position before.
-- Returns the sum bit and the carry bit.
-- Once it is written, `#eval fullAdder true true false` should print `(false, true)`.
def fullAdder (a b c : Bool) : Bool × Bool :=
  sorry

theorem fullAdder_correct (a b c : Bool) :
    bit (fullAdder a b c).1 + 2 * bit (fullAdder a b c).2 = bit a + bit b + bit c := by
  sorry



/- ============================================================================
   Part 2: an adder for numbers of any length
   ============================================================================ -/

/-
1. By hand, state the theorem `rippleAdd_correct` after `rippleAdd`: the value of
   `rippleAdd xs ys` is the sum of the values of `xs` and `ys`. Give it `by sorry` as its proof.
2. Have your agent write `rippleAdd` and prove your theorem. `rippleAdd` must be built from
   `fullAdder`, one bit at a time, and not by converting the lists to numbers.
3. Add 5 and 6 with `#eval`, using `value` to read the result.
4. Check the result as in `5_ai.lean`: no `sorryAx`, and your statement is unchanged.
5. Read `rippleAdd`. How does the carry get from one bit to the next?
-/

-- Adds two numbers given as lists of bits. Your agent will write it.
def rippleAdd (xs ys : List Bool) : List Bool :=
  sorry



/- ============================================================================
   Part 3: a multiplier
   ============================================================================ -/

/-
1. By hand, write the first line of a function `multiply` with `sorry` as its body,
   and state the theorem `multiply_correct`.
2. Have your agent write `multiply` from `rippleAdd` and prove your theorem.
3. Check the result as in part 2.
-/



/- ============================================================================
   Part 4: change the design, keep the theorems
   ============================================================================ -/

/-
Have your agent rewrite `fullAdder` using only the gate below, without changing the
statement of any theorem. Which proofs did it have to change?

    def nand (a b : Bool) : Bool := !(a && b)
-/
