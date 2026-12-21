module

public import FreeCenter.Stable.Columns

/-! Intertwining equations for the last nonzero diagonal entry,
`thm:ring`(c). Tail columns may be present even for rectangular
matrices. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}


variable {a b : R} {r : ℕ}

theorem normal_mul (a : R) (r : ℕ) (Q : Mat R n l) (i : Fin m) (hi : i.val < n) (j) :
    (normal a r m n * Q) i j = diagonalAt a r i.val * Q ⟨i.val,hi⟩ j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (⟨i.val,hi⟩ : Fin n) (Finset.mem_univ _)]
  · simp [normal]
  · intro k _ h
    have hh : i.val ≠ k.val := fun e => h (Fin.ext e.symm)
    simp [normal,hh]

theorem mul_normal (P : Mat R l m) (a : R) (r n) (i : Fin l) (j : Fin n) (hj : j.val < m) :
    (P * normal a r m n) i j = P i ⟨j.val,hj⟩ * diagonalAt a r j.val := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (⟨j.val,hj⟩ : Fin m) (Finset.mem_univ _)]
  · simp [normal]
  · intro k _ h
    have hh : k.val ≠ j.val := fun e => h (Fin.ext e)
    simp [normal,hh]

theorem mul_normal_past (P : Mat R l m) (a : R) (r n) (i : Fin l) (j : Fin n) (hj : r ≤ j.val) :
    (P * normal a r m n) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have : normal a r m n k j = 0 := by
    rw [normal_apply]
    split_ifs <;> first | rfl | omega
  rw [this,mul_zero]

def Intertwines (a b : R) (r : ℕ) (P : Mat R m m) (Q : Mat R n n) :=
  normal a (r+1) m n * Q = P * normal b (r+1) m n

namespace Intertwines

variable {P : Mat R m m} {Q : Mat R n n}
    (h : Intertwines a b r P Q) (hm : r < m) (hn : r < n)
include h hm hn

theorem last :
    a * Q ⟨r,hn⟩ ⟨r,hn⟩ = P ⟨r,hm⟩ ⟨r,hm⟩ * b := by
  have he := congrArg (fun A : Mat R m n => A ⟨r,hm⟩ ⟨r,hn⟩) (show _ = _ from h)
  rw [normal_mul _ _ _ _ hn,mul_normal _ _ _ _ _ _ hm] at he
  simpa only [diagonalAt,lt_self_iff_false,ite_false,ite_true] using he

theorem earlier (i : Fin n) (hi : i.val < r) :
    Q i ⟨r,hn⟩ = P ⟨i.val,hi.trans hm⟩ ⟨r,hm⟩ * b := by
  have he := congrArg (fun A : Mat R m n => A ⟨i.val,hi.trans hm⟩ ⟨r,hn⟩) (show _ = _ from h)
  rw [normal_mul _ _ _ (⟨i.val,hi.trans hm⟩ : Fin m) i.isLt,mul_normal _ _ _ _ _ _ hm] at he
  simpa only [diagonalAt,show i.val+1 < r+1 by omega,lt_self_iff_false,
    ite_false,ite_true,one_mul] using he

theorem later [NoZeroDivisors R] (ha : a ≠ 0) (i : Fin n) (hi : r < i.val) :
    Q ⟨r,hn⟩ i = 0 := by
  have he := congrArg (fun A : Mat R m n => A ⟨r,hm⟩ i) (show _ = _ from h)
  rw [normal_mul _ _ _ _ hn,mul_normal_past _ _ _ _ _ _ hi] at he
  simpa [diagonalAt,ha] using he

end Intertwines

theorem intertwining (h : Equivalent (normal a (r+1) m n) (normal b (r+1) m n)) :
    ∃ (P : (Mat R m m)ˣ) (Q : (Mat R n n)ˣ), Intertwines a b r P.val Q.val ∧
      Intertwines b a r (P⁻¹).val (Q⁻¹).val := by
  obtain ⟨P,Q,he⟩ := h
  refine ⟨P⁻¹,Q,?_,?_⟩
  · rw [Intertwines,← he,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  · rw [Intertwines,← he,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,inv_inv]

end Reduction
end
end FreeCenter
