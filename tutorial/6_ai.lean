/- AI 2: build a verified adder with your agent -/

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

/- Part 1: a full adder -/

-- Adds three bits: one bit from each number, and the carry from the position before.
-- Returns the sum bit and the carry bit.
-- Once it is written, `#eval fullAdder true true false` should print `(false, true)`.
def fullAdder (a b c : Bool) : Bool × Bool :=
  sorry

theorem fullAdder_correct (a b c : Bool) :
    bit (fullAdder a b c).1 + 2 * bit (fullAdder a b c).2 = bit a + bit b + bit c := by
  sorry

/-
1. By hand, write `fullAdder`.

2. Give your agent this prompt:

     Prove `fullAdder_correct` in tutorial/6_ai.lean. Do not change `fullAdder` or the
     statement, do not use `sorry`, and do not add axioms. If the statement is false,
     do not prove it: tell me the inputs for which it fails. Check your work with the
     lean-lsp tools instead of compiling the file.

3. If your adder was wrong, correct it by hand and ask again.
-/

/- Part 2: an adder for numbers of any length -/

-- Adds two numbers given as lists of bits. Your agent will write it.
def rippleAdd (xs ys : List Bool) : List Bool :=
  sorry

/-
1. By hand, state the theorem `rippleAdd_correct` below this comment: the value of
   `rippleAdd xs ys` is the sum of the values of `xs` and `ys`. Give it `by sorry` as its proof.

2. Give your agent this prompt:

     In tutorial/6_ai.lean, write `rippleAdd` and prove `rippleAdd_correct`. Build `rippleAdd`
     from `fullAdder`, one bit at a time; do not convert the lists to numbers. Do not change
     `fullAdder` or the statement of any theorem, do not use `sorry`, and do not add axioms.
     Check your work with the lean-lsp tools instead of compiling the file, and continue
     until the file has no errors and no warnings.

3. Add 5 and 6 with `#eval`, using `value` to read the result.
4. Add `#print axioms rippleAdd_correct`. It must not list `sorryAx`.
5. Check that your statement is unchanged, for example with `git diff`.
6. Read `rippleAdd`. How does the carry get from one bit to the next?
-/

/- Part 3: a multiplier -/

/-
1. By hand, write the first line of a function `multiply` with `sorry` as its body,
   and state the theorem `multiply_correct`.
2. Ask your agent to write `multiply` from `rippleAdd` and to prove the theorem.
   Write the prompt yourself.
3. Check the result as in part 2.
-/

/- Part 4: change the design, keep the theorems -/

/-
Ask your agent to rewrite `fullAdder` using only the gate below, without changing the
statement of any theorem. Which proofs did it have to change?

    def nand (a b : Bool) : Bool := !(a && b)
-/
