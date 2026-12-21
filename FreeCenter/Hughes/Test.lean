module

public import FreeCenter.Hughes.Images

/-! Full linear pencils invert in the ordered series of a free group.
A nonzero left kernel row gives, by the edge projection, a strict
dimension loss common to all substitutions (`rem:L537`). -/

@[expose] public section

namespace FreeCenter

universe u v w

noncomputable section

namespace Hughes


namespace MN

open scoped Pointwise

variable {G A : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G] [DivisionRing A] [MulSemiringAction G A]

local notation "S" => Series G A

open SkewGroup
local notation "R" => SkewMonoidAlgebra A G

open Matrix Module
local notation "c" => constants (inc A G)
variable {n : Type} [Fintype n]

variable {ι : Type*} [DecidableEq ι] (b : FreeGroupBasis ι G)

variable (P : Matrix n n (SkewMonoidAlgebra A G)) (hp : ∀ i j, Pencil b (P i j))

include hp

theorem row_edge (a : ι) (x : n → S) :
    cut (gate b a) ∘ vecMul x (P.map (inc A G)) =
      vecMul (cut (gate b a) ∘ x) (P.map (inc A G)) +
        component (inc A G) P (fun i => coeff (x i) 1) (b a) := by
  funext j
  change cut (gate b a) (∑ i, x i * inc A G (P i j)) =
    (∑ i, cut (gate b a) (x i) * inc A G (P i j)) +
      ∑ i, c (coeff (x i) 1) * inc A G (SkewMonoidAlgebra.single (b a) ((P i j).coeff (b a)))
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inc_single,edge _ _ _ (hp i j)]

theorem in_rows (x : n → S) (hx : vecMul x (P.map (inc A G)) = 0)
    (t g : G) (hg : g ∈ exps P) :
    c ∘ part P (slice t ∘ x) g ∈
      (Rows.extend c (rowSpace x)).map (P.map (inc A G)).vecMulLinear := by
  apply components_in (inc A G) P _ _ _ _ g hg
  · exact ⟨_,Rows.basic _ (slice_mem x t),rfl⟩
  intro q hq hn
  obtain ⟨i,j,hij⟩ := (mem_exps P q).mp hq
  obtain ⟨a,rfl⟩ := (hp i j _ hij).resolve_left hn
  let y := (mono t⁻¹ 1 : S) • x
  have hy : vecMul y (P.map (inc A G)) = 0 := by
    rw [show y = _ from rfl,smul_vecMul,hx,smul_zero]
  have hc : (fun i => coeff (y i) 1) = slice t ∘ x := by
    funext l
    change coeff (mono t⁻¹ 1 * x l) 1 = slice t (x l)
    rw [mono_left,inv_inv,mul_one,one_mul,slice_apply]
  have he := row_edge b P hp a y
  rw [hy,hc, show cut (gate b a) ∘ (0 : n → S) = 0 from funext fun _ => map_zero _] at he
  have hv := cut_mem x t⁻¹ (gate b a)
  refine ⟨_,(Rows.extend c (rowSpace x)).neg_mem hv,?_⟩
  rw [vecMulLinear_apply,neg_vecMul]
  exact (neg_eq_of_add_eq_zero_right he.symm)

theorem loss (x : n → S) (hx : vecMul x (P.map (inc A G)) = 0) (hn : x ≠ 0) :
    finrank A (targetRows P (fun t => slice t ∘ x)) < finrank A (rowSpace x) := by
  have h := target_le (inc A G) P (fun t => slice t ∘ x)
    ((Rows.extend c (rowSpace x)).map (P.map (inc A G)).vecMulLinear) (in_rows b P hp x hx)
  have he := (Submodule.finrank_mono h).trans_lt (Rows.shrink _ (mem_rows x) hn hx)
  rwa [Rows.extend_dim,Rows.extend_dim] at he

theorem test {D : Type*} [DivisionRing D] [DecidableEq n]
    (f : R →+* D) (hu : IsUnit (P.map f)) :
    IsUnit (P.map (inc A G)) := by
  apply unit_of_injective_rows
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  exact (loss b P hp x hx hn).not_ge (no_loss _ _ hu (fun t => slice t ∘ x))

end MN
end Hughes
end
end FreeCenter
