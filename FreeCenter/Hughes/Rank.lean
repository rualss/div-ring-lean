module

public import FreeCenter.Hughes.Lift

/-! Dimension comparisons for `rem:L537`. A kernel over the series
ring will give a strict dimension loss over every division ring
realization of the same skew group ring. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace Rows

open Matrix Module

variable {A D : Type*} [DivisionRing A] [DivisionRing D]
  {m n : Type} [Fintype m] [Fintype n]

theorem projection (V : Submodule A (n → A)) (j : A →+* D) :
    ∃ B : Matrix n n A,
      (∀ x ∈ V, vecMul x B = x) ∧
      ∀ y, vecMul y (B.map j) ∈ extend j V := by
  obtain ⟨B,C,hbc,hb⟩ := split V
  refine ⟨C*B,?_,?_⟩
  · intro x hx
    rw [← hb] at hx
    obtain ⟨a,rfl⟩ := hx
    rw [vecMulLinear_apply,vecMul_vecMul,← Matrix.mul_assoc,hbc,Matrix.one_mul]
  · have he := extend_range j B
    rw [hb] at he
    intro y
    rw [he,Matrix.map_mul,← vecMul_vecMul]
    exact ⟨_,rfl⟩

theorem shrink {M : Matrix n n D} (V : Submodule D (n → D)) {x : n → D}
    (hx : x ∈ V) (hne : x ≠ 0) (he : vecMul x M = 0) :
    finrank D (V.map M.vecMulLinear) < finrank D V := by
  let f := M.vecMulLinear.comp V.subtype
  have hn : (⟨x,hx⟩ : V) ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hk : f.ker ≠ ⊥ := fun h => hn ((Submodule.mem_bot D).mp
    (h ▸ (show (⟨x,hx⟩ : V) ∈ f.ker from he)))
  have hp := Submodule.one_le_finrank_iff.mpr hk
  have hr := f.finrank_range_add_finrank_ker
  have hm : LinearMap.range f = V.map M.vecMulLinear := by
    rw [show f = _ from rfl,LinearMap.range_comp,Submodule.range_subtype]
  rw [hm] at hr
  omega

theorem keep [DecidableEq n] {M : Matrix n n D} (V : Submodule D (n → D)) (hu : IsUnit M) :
    finrank D (V.map M.vecMulLinear) = finrank D V := by
  have he (x : n → D) : vecMul (vecMul x M) (↑hu.unit⁻¹ : Matrix n n D) = x := by
    rw [vecMul_vecMul,show M * (↑hu.unit⁻¹ : Matrix n n D) = 1 from hu.unit.mul_inv,
      vecMul_one]
  have hi : Function.Injective M.vecMulLinear := Function.LeftInverse.injective
    (g := fun y => vecMul y (↑hu.unit⁻¹ : Matrix n n D)) he
  have hinj : Function.Injective (M.vecMulLinear.comp V.subtype) :=
    hi.comp Subtype.val_injective
  have hh := LinearMap.finrank_range_of_inj hinj
  rwa [LinearMap.range_comp,Submodule.range_subtype] at hh

omit [Fintype n] in
theorem basic (j : A →+* D) {V : Submodule A (n → A)} {x : n → A} (h : x ∈ V) :
    j ∘ x ∈ extend j V := Submodule.subset_span ⟨x,h,rfl⟩

theorem rank_obstruction [DecidableEq n] (V U : Submodule A (n → A))
    (hl : finrank A U < finrank A V)
    (j : A →+* D) (M : Matrix n n D) (hu : IsUnit M)
    (hm : (extend j V).map M.vecMulLinear ≤ extend j U) : False := by
  have hd := Submodule.finrank_mono hm
  rw [keep _ hu, extend_dim, extend_dim] at hd
  exact hl.not_ge hd

end Rows
end Hughes
end
end FreeCenter
