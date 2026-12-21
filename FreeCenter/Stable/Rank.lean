module

public import FreeCenter.Stable.Pivot

/-! Skew rank in `thm:ring`(c). Use the left row span, so that
the matrix map on row vectors is linear over the division ring. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Reduction

open Matrix

variable {R : Type*} [Ring R] {l m n : ℕ}


variable {D : Type*} [DivisionRing D]

def rank (A : Mat D m n) := Module.finrank D A.vecMulLinear.range

theorem rank_rows (A : Mat D m n) : rank A =
    Module.finrank D (Submodule.span D (Set.range A.row)) := by
  rw [rank,range_vecMulLinear]

theorem rank_zero : rank (0 : Mat D m n) = 0 := by
  have he : (0 : Mat D m n).vecMulLinear = 0 := by ext; simp
  rw [rank,he,LinearMap.range_zero,finrank_bot]

theorem reversible (P : (Mat D n n)ˣ) : Function.Bijective P.val.vecMulLinear := by
  have he (Q : (Mat D n n)ˣ) (x) : (Q⁻¹).val.vecMulLinear (Q.val.vecMulLinear x) = x := by
    rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,Units.mul_inv,vecMul_one]
  exact ⟨Function.LeftInverse.injective (he P),
    fun x => ⟨_,by simpa only [inv_inv] using he P⁻¹ x⟩⟩

theorem row_mul (A : Mat D l m) (B : Mat D m n) :
    (A*B).vecMulLinear = B.vecMulLinear.comp A.vecMulLinear :=
  LinearMap.ext (fun v => (vecMul_vecMul v A B).symm)

theorem Equivalent.rank_eq {A B : Mat D m n} (h : Equivalent A B) : rank A = rank B := by
  obtain ⟨P,Q,rfl⟩ := h
  unfold rank
  rw [row_mul,row_mul,LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (reversible P).surjective)]
  exact (Submodule.equivMapOfInjective _ (reversible Q).injective _).finrank_eq

def mapUnit (f : R →+* D) (A : (Mat R n n)ˣ) : (Mat D n n)ˣ :=
  ⟨A.val.map f,(A⁻¹).val.map f,by rw [← Matrix.map_mul,Units.mul_inv,Matrix.map_one _ (map_zero f) (map_one f)],
    by rw [← Matrix.map_mul,Units.inv_mul,Matrix.map_one _ (map_zero f) (map_one f)]⟩

theorem Equivalent.map {A B : Mat R m n} (h : Equivalent A B) (f : R →+* D) :
    Equivalent (A.map f) (B.map f) := by
  obtain ⟨P,Q,rfl⟩ := h
  exact ⟨mapUnit f P,mapUnit f Q,by rw [Matrix.map_mul,Matrix.map_mul]; rfl⟩

theorem map_normal (f : R →+* D) (a : R) (r m n : ℕ) :
    (normal a r m n).map f = normal (f a) r m n := by
  ext i j
  simp [normal_apply,apply_ite f]

def initial (D : Type*) [DivisionRing D] (r n : ℕ) :
    (Fin r → D) →ₗ[D] Fin n → D where
  toFun x j := if h : j.val < r then x ⟨j,h⟩ else 0
  map_add' x y := by funext j; by_cases h : j.val < r <;> simp [h]
  map_smul' a x := by funext j; by_cases h : j.val < r <;> simp [h]

theorem initial_apply {r : ℕ} (x : Fin r → D) (j : Fin n) :
    initial D r n x j = if h : j.val < r then x ⟨j,h⟩ else 0 := rfl

theorem initial_injective {r} (h : r ≤ n) : Function.Injective (initial D r n) := by
  intro x y he
  funext i
  have := congrFun he (i.castLE h)
  simpa only [initial_apply,Fin.val_castLE,dite_eq_left i.isLt] using this

theorem diagonal_ne {a : D} (ha : a ≠ 0) {r i : ℕ} (hi : i < r) : diagonalAt a r i ≠ 0 := by
  unfold diagonalAt
  split_ifs <;> first | exact ha | exact one_ne_zero | omega

theorem normal_vec (a : D) (r : ℕ) (hm : r ≤ m) (v : Fin m → D) (j : Fin n) :
    (normal a r m n).vecMulLinear v j =
      if h : j.val < r then v ⟨j.val,lt_of_lt_of_le h hm⟩ * diagonalAt a r j.val else 0 := by
  rw [vecMulLinear_apply,vecMul_apply,dotProduct]
  split
  · next h =>
      rw [Finset.sum_eq_single_of_mem (⟨j.val,lt_of_lt_of_le h hm⟩ : Fin m) (Finset.mem_univ _)]
      · simp [Matrix.col,normal]
      · intro i _ hi
        have hn : i.val ≠ j.val := fun he => hi (Fin.ext he)
        simp [Matrix.col,normal,hn]
  · next h =>
      apply Finset.sum_eq_zero
      intro i _
      have hh : diagonalAt a r j.val = 0 := by unfold diagonalAt; split_ifs <;> first | rfl | omega
      by_cases he : i.val = j.val
      · simp [Matrix.col,normal,he,hh]
      simp [Matrix.col,normal,he]

theorem rank_normal {r : ℕ} {a : D} (ha : a ≠ 0) (hm : r ≤ m) (hn : r ≤ n) :
    rank (normal a r m n) = r := by
  have he : (normal a r m n).vecMulLinear.range = (initial D r n).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      refine ⟨fun i => x (i.castLE hm) * diagonalAt a r i.val,?_⟩
      funext j
      rw [initial_apply,normal_vec a r hm]
      split <;> rfl
    · rintro _ ⟨y,rfl⟩
      refine ⟨fun i => initial D r m y i * (diagonalAt a r i.val)⁻¹,?_⟩
      funext j
      rw [initial_apply,normal_vec a r hm]
      split
      · next h =>
          rw [initial_apply,dite_eq_left h]
          exact inv_mul_cancel_right₀ (diagonal_ne ha h) _
      rfl
  rw [rank,he,LinearMap.finrank_range_of_inj (initial_injective hn),Module.finrank_pi,Fintype.card_fin]

end Reduction
end
end FreeCenter
