module

public import FreeCenter.Stable.Operations

/-! Block embeddings and the prescribed rectangular diagonal in
`thm:ring`(c). Only the last nonzero entry may differ from 1. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}


def block (a : R) (B : Mat R m n) : Mat R (m+1) (n+1) :=
  Matrix.of (Fin.cons (Fin.cons a 0) fun i => Fin.cons 0 (B i))

@[simp] theorem head (a : R) (B : Mat R m n) : block a B 0 0 = a := rfl
@[simp] theorem head_right (a : R) (B : Mat R m n) (j : Fin n) : block a B 0 j.succ = 0 := by
  simp [block]
@[simp] theorem head_below (a : R) (B : Mat R m n) (i : Fin m) : block a B i.succ 0 = 0 := by
  simp [block]
@[simp] theorem tail (a : R) (B : Mat R m n) (i : Fin m) (j : Fin n) :
    block a B i.succ j.succ = B i j := by simp [block]

theorem block_mul (a b : R) (A : Mat R l m) (B : Mat R m n) :
    block a A * block b B = block (a*b) (A*B) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

theorem block_one : block (1 : R) (1 : Mat R n n) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]

def blockUnit (a : Rˣ) (A : (Mat R n n)ˣ) : (Mat R (n+1) (n+1))ˣ :=
  ⟨block a A,block (↑a⁻¹ : R) (↑A⁻¹ : Mat R n n),
    by rw [block_mul,Units.mul_inv,Units.mul_inv,block_one],
    by rw [block_mul,Units.inv_mul,Units.inv_mul,block_one]⟩

theorem Equivalent.block {a b : R} {A B : Mat R m n} (h : Equivalent A B)
    (u v : Rˣ) (e : u*a*v = b) : Equivalent (Reduction.block a A) (Reduction.block b B) := by
  obtain ⟨P,Q,rfl⟩ := h
  refine ⟨blockUnit u P,blockUnit v Q,?_⟩
  simp only [blockUnit,block_mul,e]

def diagonalAt (a : R) (r i : ℕ) : R :=
  if i+1 < r then 1 else if i+1 = r then a else 0

def normal (a : R) (r m n : ℕ) : Mat R m n :=
  Matrix.of fun i j => if i.val = j.val then diagonalAt a r i.val else 0

theorem normal_apply (a : R) (r : ℕ) (i : Fin m) (j : Fin n) :
    normal a r m n i j =
      if i.val = j.val then if i.val+1 < r then 1 else if i.val+1 = r then a else 0 else 0 := rfl

theorem normal_zero (a : R) (m n) : normal a 0 m n = 0 := by
  ext i j
  simp [normal_apply]

theorem block_normal (a : R) (r m n : ℕ) :
    block (if r = 0 then a else 1) (normal a r m n) = normal a (r+1) (m+1) (n+1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · cases r <;> simp [normal_apply]
  · simp [normal_apply]
  · simp [normal_apply]
  · simp [normal_apply]

theorem single_normal (a : R) (m n : ℕ) :
    block a (0 : Mat R m n) = normal a 1 (m+1) (n+1) := by
  simpa only [normal_zero,ite_true] using block_normal a 0 m n

end Reduction
end
end FreeCenter
