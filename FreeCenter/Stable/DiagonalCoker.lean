module

public import FreeCenter.Stable.Torsion

/-! The free summands and the torsion coordinate of a rectangular
normal form, in the proof of `thm:ring`(c). -/

@[expose] public section

namespace FreeCenter

universe u v w z

noncomputable section

namespace Reduction

open Matrix MulOpposite

variable {E R : Type*} [DivisionRing E] [Ring R]
  {m n r : ℕ}

theorem normal_at (a : R) (x : Fin n → R) (i : Fin m) (hi : i.val < n) :
    (normal a (r+1) m n).mulVec x i = diagonalAt a (r+1) i.val * x ⟨i.val,hi⟩ := by
  change (∑ j, normal a (r+1) m n i j * x j) = _
  rw [Finset.sum_eq_single_of_mem (⟨i.val,hi⟩ : Fin n) (Finset.mem_univ _)]
  · simp [normal]
  intro j _ hj
  have hn : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
  simp [normal,hn]

theorem normal_later (a : R) (x : Fin n → R) (i : Fin m) (hi : r < i.val) :
    (normal a (r+1) m n).mulVec x i = 0 := by
  change ∑ j, normal a (r+1) m n i j * x j = 0
  apply Finset.sum_eq_zero
  intro j _
  change normal a (r+1) m n i j * x j = 0
  rw [normal_apply]
  split_ifs <;> first | rw [zero_mul] | omega

variable (a : R) (hm : r < m) (hn : r < n)
local notation "B" => normal a (r+1) m n

include hn in
/-- Classes modulo the image of the normal matrix. The coordinates
below the pivot are free, the pivot is taken modulo aR. -/
theorem normal_zero_iff (x : Fin m → R) :
    cls B x = 0 ↔ (∀ j : Fin m, r < j.val → x j = 0) ∧ ∃ z, a*z = x ⟨r,hm⟩ := by
  rw [cls_zero]
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨fun j hj => normal_later a y j hj, y ⟨r,hn⟩,?_⟩
    rw [normal_at a y _ hn]
    simp [diagonalAt]
  rintro ⟨ht,z,hz⟩
  let y (j : Fin n) : R := if h : j.val < r then x ⟨j.val,h.trans hm⟩ else z
  refine ⟨y,funext fun j => ?_⟩
  rcases lt_trichotomy j.val r with hj|hj|hj
  · rw [normal_at _ _ _ (hj.trans hn)]
    simp [diagonalAt,y,hj]
  · have hh : j = ⟨r,hm⟩ := Fin.ext hj
    subst j
    rw [normal_at _ _ _ hn]
    simpa [diagonalAt,y] using hz
  exact (normal_later _ _ _ hj).trans (ht _ hj).symm

variable [Nontrivial R] (T : Alternating E R)

include hm hn in
theorem normal_torsion {a : R} (ha : a ≠ 0) (x : Fin m → R) :
    cls (normal a (r+1) m n) x ∈ torsion T (normal a (r+1) m n) ↔
      ∀ j : Fin m, r < j.val → x j = 0 := by
  rw [torsion_iff]
  constructor
  · rintro ⟨u,hu,he⟩ j hj
    rw [← map_smul] at he
    have hh := ((normal_zero_iff a hm hn _).mp he).1 j hj
    by_contra h
    exact T.mul_ne h hu hh
  intro h
  obtain ⟨u,v,hu,hv⟩ := T.common_right (x ⟨r,hm⟩) a ha
  refine ⟨u,hu,?_⟩
  rw [← map_smul,normal_zero_iff a hm hn]
  exact ⟨fun j hj => by change x j * u = 0; rw [h _ hj,zero_mul],v,hv.symm⟩

end Reduction
end
end FreeCenter
