/- Type classes are heavily used in Lean -/
namespace Example

class Mul (α : Type u) where
  mul : α → α → α

infixl:70 " *' " => Mul.mul

def square [Mul α] (a : α) := a *' a

instance : Mul Nat where
  mul := Nat.mul

#eval square 5

class Semigroup (α : Type u) extends Mul α where
  mul_assoc : ∀ a b c : α, (a *' b) *' c = a *' (b *' c)

instance : Semigroup Nat where
  mul := Nat.mul
  mul_assoc := Nat.mul_assoc

example : 1 *' 2 *' 3 = 1 *' (2 *' 3) := Semigroup.mul_assoc 1 2 3

end Example
