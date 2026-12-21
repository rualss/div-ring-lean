module

public import FreeCenter.Stable.Rank

/-! The other rank convention for `thm:ring`(c). Right columns
are left rows over the opposite division ring. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}


open MulOpposite

def dual (A : Mat R m n) : Mat Rᵐᵒᵖ n m := Matrix.of fun i j => op (A j i)

theorem dual_one : dual (1 : Mat R n n) = 1 := by
  ext i j
  simp [dual,Matrix.one_apply,eq_comm,apply_ite op]

theorem dual_mul (A : Mat R l m) (B : Mat R m n) : dual (A*B) = dual B * dual A := by
  ext i j
  simp [dual,Matrix.mul_apply]

def dual_unit (P : (Mat R n n)ˣ) : (Mat Rᵐᵒᵖ n n)ˣ :=
  ⟨dual P.val,dual (P⁻¹).val,by rw [← dual_mul,Units.inv_mul,dual_one],
    by rw [← dual_mul,Units.mul_inv,dual_one]⟩

theorem Equivalent.dual_eq {A B : Mat R m n} (h : Equivalent A B) :
    Equivalent (dual A) (dual B) := by
  obtain ⟨P,Q,rfl⟩ := h
  exact ⟨dual_unit Q,dual_unit P,by rw [dual_mul,dual_mul,Matrix.mul_assoc]; rfl⟩

theorem dual_normal (a : R) (r m n) :
    dual (normal a r m n) = normal (op a) r n m := by
  ext i j
  by_cases h : i.val = j.val
  · simp [dual,normal_apply,h,apply_ite op]
  simp [dual,normal_apply,h,Ne.symm h]

variable {D : Type*} [DivisionRing D]

def columnRank (A : Mat D m n) := rank (dual A)

theorem column_span (A : Mat D m n) : columnRank A =
    Module.finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ (Set.range fun j i => op (A i j))) :=
  rank_rows _

variable {k : Type v} [Field k] (T : Twins.{u} k)

theorem both_ranks {A : Mat T.R m n} {a : T.R} {r : ℕ} (ha : a ≠ 0)
    (hm : r ≤ m) (hn : r ≤ n) (h : Equivalent A (normal a r m n)) :
    rank (A.map T.ofR) = r ∧ columnRank (A.map T.ofR) = r := by
  have he := h.map T.ofR
  rw [map_normal] at he
  have hd := (map_ne_zero_iff T.ofR T.full.injective).mpr ha
  refine ⟨he.rank_eq.trans (rank_normal hd hm hn),he.dual_eq.rank_eq.trans ?_⟩
  rw [dual_normal]
  exact rank_normal (op_ne_zero_iff _ |>.mpr hd) hn hm

theorem ranked (h : T.Rich) (ht : T.UnitTransitive)
    (A : Mat T.R m n) {r : ℕ} (hr : 0 < r) (ha : rank (A.map T.ofR) = r) :
    r ≤ m ∧ r ≤ n ∧ columnRank (A.map T.ofR) = r ∧
    ∃ q : ℕ, Equivalent A (normal (T.δ^q) r m n) := by
  have hz : A ≠ 0 := by
    rintro rfl
    rw [Matrix.map_zero _ (map_zero _),rank_zero] at ha
    omega
  obtain ⟨s,q,_,hm,hn,he⟩ := reduce_nonzero T h ht hz
  obtain ⟨h₁,h₂⟩ := both_ranks T (T.delta_power _).1 hm hn he
  obtain rfl := h₁.symm.trans ha
  exact ⟨hm,hn,h₂,q,he⟩

end Reduction
end
end FreeCenter
