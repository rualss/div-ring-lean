module

public import FreeCenter.Stable.TorsionSize

/-! The other side of the cokernel assertion in `thm:ring`(c).
Left rows are right columns over the opposite ring. -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Reduction

open Matrix MulOpposite

variable {E R : Type*} [DivisionRing E] [Ring R]
  {m n r : ℕ}

theorem dual_columns (A : Mat R m n) (x : Fin m → R) :
    (dual A).mulVec (op ∘ x) = op ∘ vecMul x A := by
  funext j
  change ∑ i, op (A i j) * op (x i) = opAddEquiv (∑ i, x i * A i j)
  rw [map_sum]
  rfl

theorem both_sizes [Nontrivial R] (T : Alternating E R) (a : R)
    {A : Mat R m n} (hm : r < m) (hn : r < n)
    (h : Equivalent A (normal a (r+1) m n)) (ha : a ≠ 0) :
    TorsionSize T A (2*T.degree a) ∧ TorsionSize T.dual (dual A) (2*T.degree a) := by
  have he := h.dual_eq
  rw [dual_normal] at he
  have hd := torsion_size T.dual (op a) hn hm he ((op_ne_zero_iff _).mpr ha)
  rw [T.degree_dual ha] at hd
  exact ⟨torsion_size T a hm hn h ha,hd⟩

variable {k : Type v} [Field k] (T : Twins.{u} k)

/-- Both cokernel conventions have finite torsion of E-dimension
2q whenever the matrix has the indicated normal form. -/
theorem torsion_formula {A : Mat T.R m n} {q : ℕ}
    (hr : 0 < r) (hm : r ≤ m) (hn : r ≤ n)
    (h : Equivalent A (normal (T.δ^q) r m n)) :
    TorsionSize T.alt A (2*q) ∧ TorsionSize T.alt.dual (dual A) (2*q) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨ha,hq⟩ := T.delta_power q
    have hh := both_sizes T.alt _ hm hn h ha
    rwa [hq] at hh

theorem classified (h : T.Rich) (ht : T.UnitTransitive)
    (A : Mat T.R m n) (hr : 0 < r) (ha : rank (A.map T.ofR) = r) :
    ∃! q : ℕ, Equivalent A (normal (T.δ^q) r m n) ∧
      TorsionSize T.alt A (2*q) ∧ TorsionSize T.alt.dual (dual A) (2*q) := by
  obtain ⟨hm,hn,_,q,hq,hu⟩ := normal_form T h ht A hr ha
  exact ⟨q,⟨hq,torsion_formula T hr hm hn hq⟩,fun p hp => hu p hp.1⟩

end Reduction
end
end FreeCenter
