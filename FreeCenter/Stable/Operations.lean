module

public import FreeCenter.Stable.Sum
public import Mathlib.LinearAlgebra.Matrix.Swap

/-! Two-sided equivalence and shears over a noncommutative ring for
the rectangular matrix assertion in `thm:ring`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}


abbrev Mat (R : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) R

def Equivalent (A B : Mat R m n) : Prop :=
  ∃ (P : (Mat R m m)ˣ) (Q : (Mat R n n)ˣ), P.val * A * Q.val = B

variable {A B C : Mat R m n}

@[refl] theorem Equivalent.refl (A : Mat R m n) : Equivalent A A := ⟨1,1,by simp⟩

@[symm] theorem Equivalent.symm (h : Equivalent A B) : Equivalent B A := by
  obtain ⟨P,Q,rfl⟩ := h
  exact ⟨P⁻¹,Q⁻¹,by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]⟩

@[trans] theorem Equivalent.trans (h : Equivalent A B) (h' : Equivalent B C) :
    Equivalent A C := by
  obtain ⟨P,Q,rfl⟩ := h
  obtain ⟨P',Q',rfl⟩ := h'
  exact ⟨P'*P,Q*Q',by simp [Matrix.mul_assoc]⟩

theorem Equivalent.left (A : Mat R m n) (P : (Mat R m m)ˣ) : Equivalent A (P.val*A) :=
  ⟨P,1,by simp⟩

theorem Equivalent.right (A : Mat R m n) (Q : (Mat R n n)ˣ) : Equivalent A (A*Q.val) :=
  ⟨1,Q,by simp⟩

def exchange (R : Type*) [Ring R] (i j : Fin n) : (Mat R n n)ˣ :=
  ⟨Matrix.swap R i j,Matrix.swap R i j,swap_mul_self ..,swap_mul_self ..⟩

theorem Equivalent.move (A : Mat R m n) (i i' : Fin m) (j j' : Fin n) :
    ∃ B, Equivalent A B ∧ B i j = A i' j' := by
  refine ⟨_,⟨exchange R i i',exchange R j j',rfl⟩,?_⟩
  exact (mul_swap_apply_left ..).trans (swap_mul_apply_left ..)

def col (a : Fin m → R) : Mat R (m+1) (m+1) :=
  Matrix.of (Fin.cons 0 (fun i => Fin.cons (a i) 0))

def row (a : Fin n → R) : Mat R (n+1) (n+1) :=
  Matrix.of (Fin.cons (Fin.cons 0 a) 0)

theorem col_zero (a : Fin m → R) : col a * col a = 0 := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> simp [col]

theorem row_zero (a : Fin n → R) : row a * row a = 0 := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> simp [row]

def shear {S : Type*} [Ring S] (x : S) (hx : x*x = 0) : Sˣ :=
  ⟨1+x,1-x,by rw [add_mul,one_mul,mul_sub,mul_one,hx,sub_zero,sub_add_cancel],
    by rw [mul_add,mul_one,sub_mul,one_mul,hx,sub_zero,sub_add_cancel]⟩

def lower (a : Fin m → R) := shear _ (col_zero a)
def upper (a : Fin m → R) := shear _ (row_zero a)

theorem lower_zero (a : Fin m → R) (A : Mat R (m+1) n) (j) :
    ((lower a).val*A) 0 j = A 0 j := by
  rw [show (lower a).val = (1 : Mat R (m+1) (m+1)) + col a from rfl]
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
  simp [col]

theorem lower_succ (a : Fin m → R) (A : Mat R (m+1) n) (i : Fin m) (j) :
    ((lower a).val*A) i.succ j = A i.succ j + a i * A 0 j := by
  rw [show (lower a).val = (1 : Mat R (m+1) (m+1)) + col a from rfl]
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [col]

theorem upper_zero (A : Mat R m (n+1)) (a : Fin n → R) (i) :
    (A*(upper a).val) i 0 = A i 0 := by
  rw [show (upper a).val = (1 : Mat R (n+1) (n+1)) + row a from rfl]
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [row]

theorem upper_succ (A : Mat R m (n+1)) (a : Fin n → R) (i) (j : Fin n) :
    (A*(upper a).val) i j.succ = A i j.succ + A i 0 * a j := by
  rw [show (upper a).val = (1 : Mat R (n+1) (n+1)) + row a from rfl]
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [row]

theorem add_head (i : Fin m) (x : R) (A : Mat R (m+1) n) (j) :
    ((upper (Pi.single i x)).val*A) 0 j = A 0 j + x * A i.succ j := by
  rw [show (upper (Pi.single i x)).val = (1 : Mat R (m+1) (m+1)) + row (Pi.single i x) from rfl]
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [row,Pi.single_apply,ite_mul]

end Reduction
end
end FreeCenter
