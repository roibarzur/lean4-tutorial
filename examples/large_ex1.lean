module

import Mathlib

#check Even

#eval Even 2
#eval Even 3

open Finset

lemma even_of_even_add_even
  {n m : ℕ}
  (hn : Even n)
  (hm : Even m)
  : Even (n + m)
  := by
    unfold Even at *
    obtain ⟨rn, hrn⟩ := hn
    obtain ⟨rm, hrm⟩ := hm
    use rn + rm
    rw [hrn, hrm]
    ring

lemma even_two' : Even 2 := by
  unfold Even
  use 1

example : Even 4 := even_of_even_add_even even_two' even_two'

theorem even_of_sum_even
  {ι : Type*}
  (I : Finset ι)
  (nums : ι → ℕ)
  (hnums : ∀ i ∈ I, Even (nums i))
  : Even (∑ i ∈ I, nums i)
  := by
    classical
    induction I using Finset.induction_on
    case empty =>
      rw [sum_empty]
      norm_num
    case insert n I n_not_in_I even_sum_I =>
      rw [Finset.sum_insert]
      apply even_of_even_add_even
      · apply hnums
        exact mem_insert_self n I

      · apply even_sum_I
        intro i iI
        apply hnums
        exact mem_insert_of_mem iI

      · exact n_not_in_I

example : Even 8 := by
  have eight_eq : 8 = ∑ i : Fin 4, 2 := by rfl
  rw [eight_eq]

  apply even_of_sum_even
  intro i _
  fin_cases i <;> exact even_two'
