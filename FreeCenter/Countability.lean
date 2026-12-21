module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.RingTheory.SimpleRing.DivisionRing

/-! Scope of the abstract (lines 73–75), compared with §1 and Theorem 1.
The cardinality restriction below follows from positive generation alone. -/

public section

namespace FreeCenter

/-- A positive generating pair makes every element the value of a finite binary word. -/
theorem countable_of_positive_pair {G : Type*} [Monoid G] {a b : G}
    (gen : Subsemigroup.closure ({a, b} : Set G) = ⊤) : Countable G := by
  let letter : Bool → G := fun bit => if bit then a else b
  apply Function.Surjective.countable (f := fun w : List Bool => (w.map letter).prod)
  intro x
  have hx : x ∈ Subsemigroup.closure ({a, b} : Set G) := gen.symm ▸ Subsemigroup.mem_top x
  induction hx using Subsemigroup.closure_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨[true], by simp [letter]⟩
    · exact ⟨[false], by simp [letter]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp⟩

variable {D : Type*} [DivisionRing D]

/-- Every element of a division ring is zero or represented by a unit. -/
theorem countable_of_positive_units {a b : Dˣ}
    (gen : Subsemigroup.closure ({a, b} : Set Dˣ) = ⊤) : Countable D := by
  have : Countable Dˣ := countable_of_positive_pair gen
  apply Function.Surjective.countable (f := fun u : Option Dˣ => (u.map Units.val).getD 0)
  intro x
  by_cases hx : x = 0
  · exact ⟨none, hx.symm⟩
  · exact ⟨some (Units.mk0 x hx), rfl⟩

/-- The abstract cannot hold for an uncountable base field. Even a unital
embedding, without the centrality requirement, would contradict countability. -/
theorem no_positive_pair_over_uncountable {k : Type*} [Field k] [Uncountable k]
    (ι : k →+* D) (a b : Dˣ) : Subsemigroup.closure ({a, b} : Set Dˣ) ≠ ⊤ := by
  intro gen
  have : Countable D := countable_of_positive_units gen
  exact Uncountable.not_countable ι.injective.countable

end FreeCenter
