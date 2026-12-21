module

public import FreeCenter.Full
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Base change for finite left row spaces, for the linear pencil
test in `rem:L537`. The two division rings may be noncommutative. -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace Rows

open Matrix Module

variable {A D : Type*} [DivisionRing A] [DivisionRing D]
  {m n : Type} [Fintype m] [Fintype n]

/-- Extend the row space along a division ring embedding. -/
def extend (j : A →+* D) (V : Submodule A (n → A)) : Submodule D (n → D) :=
  Submodule.span D ((fun x => j ∘ x) '' (V : Set (n → A)))

omit [Fintype n] in
theorem extend_span (j : A →+* D) (s : Set (n → A)) :
    extend j (Submodule.span A s) = Submodule.span D ((fun x => j ∘ x) '' s) := by
  apply le_antisymm _ (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change j ∘ x ∈ _
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero =>
    rw [show j ∘ (0 : n → A) = 0 from funext fun _ => map_zero j]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [show j ∘ (x+y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [show j ∘ (a • x) = j a • (j ∘ x) from funext fun _ => map_mul j _ _]
    exact Submodule.smul_mem _ _ hx

omit [Fintype n] in
theorem extend_range (j : A →+* D) (B : Matrix m n A) :
    extend j (LinearMap.range B.vecMulLinear) = LinearMap.range (B.map j).vecMulLinear := by
  rw [range_vecMulLinear,range_vecMulLinear,extend_span,← Set.range_comp]
  rfl

omit [Fintype n] in
theorem represent (f : (m → A) →ₗ[A] (n → A)) : ∃ B : Matrix m n A, B.vecMulLinear = f := by
  classical
  refine ⟨Matrix.of fun i => f (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro x
  rw [vecMulLinear_apply,vecMul_eq_sum]
  have hx : (∑ i, x i • (Pi.single i 1 : m → A)) = x := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  exact (show (∑ i, x i • f (Pi.single i 1)) = f x from by
    simpa only [map_sum,map_smul] using congrArg f hx)

theorem split (V : Submodule A (n → A)) :
    ∃ (B : Matrix (Fin (finrank A V)) n A) (C : Matrix n (Fin (finrank A V)) A),
      B*C = 1 ∧ LinearMap.range B.vecMulLinear = V := by
  let e := (finBasis A V).equivFun.symm
  let f := V.subtype.comp e.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨B,hB⟩ := represent f
  obtain ⟨C,hC⟩ := represent g
  refine ⟨B,C,?_,?_⟩
  · rw [← hC,← hB] at hg
    ext a b
    have he := DFunLike.congr_fun hg (Pi.single a 1)
    change vecMul (vecMul _ B) C = _ at he
    rw [vecMul_vecMul,single_vecMul,one_smul] at he
    exact (congrFun he b).trans (by simp [Pi.single_apply,Matrix.one_apply,eq_comm])
  rw [hB,show f = _ from rfl,LinearMap.range_comp,e.range,Submodule.map_top,
    Submodule.range_subtype]

theorem extend_dim (j : A →+* D) (V : Submodule A (n → A)) :
    finrank D (extend j V) = finrank A V := by
  obtain ⟨B,C,hbc,hb⟩ := split V
  have hi : Function.Injective ((B.map j).vecMulLinear) := by
    have h (x) : (C.map j).vecMulLinear ((B.map j).vecMulLinear x) = x := by
      rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,← Matrix.map_mul,
        hbc, Matrix.map_one _ (map_zero j) (map_one j),vecMul_one]
    exact Function.LeftInverse.injective (g := (C.map j).vecMulLinear) h
  have he := extend_range j B
  rw [hb] at he
  rw [he,LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

end Rows
end Hughes
end
end FreeCenter
